#include <algorithm>
#include <bit>
#include <fstream>
#include <map>
#include <stdexcept>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using U = std::uint64_t;
using I = std::int64_t;
constexpr U y=10000, t=100, cut=7;

struct Sieve {
    U cap;
    std::vector<std::uint16_t> least;
    std::vector<U> small, large, primes;
    std::vector<int> mu;
    Sieve(U top) : cap(top),least((top+1)/2),mu(y+1) {
        for (U p=3;p*p<=cap;p+=2) if (!least[p/2])
            for(U n=p*p;n<=cap;n+=p*2) if(!least[n/2]) least[n/2]=p;
        primes.push_back(2);
        for(U n=3;n<=cap;n+=2) if(!least[n/2]){
            if(n<=y) { primes.push_back(n); if(n>t) small.push_back(n); }
            else large.push_back(n);
        }
        mu[1]=1;
        for(U m=2;m<=y;++m) {
            U p=factor(m);
            mu[m]=(m/p)%p ? -mu[m/p] : 0;
        }
    }
    U factor(U n) const {
        if(n==1)return UINT64_MAX;
        if(n%2==0)return 2;
        return least[n/2]?least[n/2]:n;
    }
};

struct Grid {
    I Q;
    long double step;
    struct Row { U k,c0,d0,c1,d1,next; };
    U limit=0;
    std::vector<Row> rows;
    std::map<U,I> anchors;
    bool useTwo=false;
    std::vector<std::uint32_t> exact;
    void loadExact(const std::string& filename) {
        std::ifstream in(filename,std::ios::binary|std::ios::ate);
        if(!in || in.tellg()<=0 || U(in.tellg())%4)throw std::runtime_error("odd index file");
        exact.resize(U(in.tellg())/4);
        in.seekg(0);
        in.read(reinterpret_cast<char*>(exact.data()),exact.size()*4);
        if(!in)throw std::runtime_error("short odd index file");
    }
    void load(const std::string& filename) {
        std::ifstream in(filename,std::ios::binary);
        char magic[8];
        U q,num,points;
        auto read=[&](auto& data){in.read(reinterpret_cast<char*>(&data),sizeof(data));};
        read(magic); read(q); read(limit); read(num); read(points);
        if(!in || std::string(magic,8)!="LmoGrid1" || q!=U(Q) || num>100000 || points>100000)
            throw std::runtime_error("invalid slab header");
        rows.resize(num);
        for(auto& r:rows) read(r);
        for(U j=0;j<points;++j){U n,k; read(n); read(k); anchors[n]=k;}
        if(!in) throw std::runtime_error("incomplete slab file");
    }
    I bucket(U z, I dir=1) const {
        if(!exact.empty()){
            if(z%2==0)throw std::invalid_argument("odd integer required");
            return exact.at(z/2);
        }
        if(rows.empty())return std::floor(std::log((long double)z)/step);
        if(z==1)return 0;
        if(z==0 || z>limit)throw std::out_of_range("integer slab");
        const unsigned shift=std::max(0,int(std::bit_width(z))-13);
        const U group=z>>shift;
        const U off=z-(group<<shift);
        const auto& r=rows.at(4096*shift+group-1);
        U lo=r.k+((r.c0+r.d0*off)>>32);
        if(dir>=0)return lo;
        if(useTwo)return lo+1;
        return std::min(r.next,r.k+1+((r.c1+r.d1*off)>>32))-1;
    }
    I anchor(U z) const {return rows.empty()&&exact.empty()?bucket(z):anchors.at(z);}
    U last(I idx, U cap, I dir) const {
        if(!exact.empty()){
            if(idx<0)return 0;
            const auto it=std::upper_bound(exact.begin(),exact.begin()+(cap+1)/2,U(idx));
            return it==exact.begin()?0:2*U(it-exact.begin())-1;
        }
        if(!rows.empty()) {
            if(idx<0)return 0;
            U lo=0,hi=cap;
            while(lo<hi){
                U m=lo+(hi-lo+1)/2;
                if(bucket(m,dir)<=idx)lo=m; else hi=m-1;
            }
            return lo;
        }
        if(idx<0)return 0;
        if ((idx+1)*step >= std::log((long double)cap)+0.01L) return cap;
        U r=std::min(cap, (U)std::exp((idx+1)*step));
        while(r>0 && bucket(r)>idx)--r;
        while(r<cap && bucket(r+1)<=idx)++r;
        return r;
    }
};

// Enumerate sorted short prefixes. A last factor is selected by rank.
// The weight of a completed small multiset is its number of distinct factors minus one.
struct Multisets {
    const Sieve& s;
    const Grid& grid;
    U x;
    I mode, K, firstBig;
    std::vector<I> idx;
    Multisets(const Sieve& sieve,const Grid& g,U n,I side) :
        s(sieve),grid(g),x(n),mode(side),K(g.anchor(n)),firstBig(g.bucket(sieve.large[0],side)) {
        for(U p:s.small)idx.push_back(grid.bucket(p,side));
        // Only small-prime indices are needed; the large-prime vector can be searched by value.
    }
    I bound(std::size_t start,I label,U left) const {
        if(mode==0)return std::upper_bound(s.small.begin()+start,s.small.end(),left)-s.small.begin();
        return std::upper_bound(idx.begin()+start,idx.end(),label)-idx.begin();
    }
    U pure(int rest,std::size_t start,I room,U left,U distinct,int depth) const {
        if(rest==1) {
            const std::size_t end=bound(start,room,left);
            if(end<=start)return 0;
            return (end-start)*distinct-1;
        }
        U answer=0;
        for(std::size_t j=start;j<s.small.size();++j) {
            const U p=s.small[j];
            if(mode==0) {
                U rem=left;
                for(int k=0;k<rest && rem>=1;++k)rem/=p;
                if(!rem)break;
            } else if(rest*idx[j]>room)break;
            answer+=pure(rest-1,j,room-idx[j],left/p,distinct+(depth==0 || j!=start),depth+1);
        }
        return answer;
    }
    U mixed(int rest,std::size_t start,I room,U left,U distinct,int depth) const {
        if(rest==0) {
            if(distinct<=1)return 0;
            U limit=mode==0?std::min(left,s.cap):grid.last(room,s.cap,mode);
            return (distinct-1)*(std::upper_bound(s.large.begin(),s.large.end(),limit)-s.large.begin());
        }
        U ans=0;
        for(std::size_t j=start;j<s.small.size();++j) {
            U p=s.small[j];
            if(mode==0) {
                U rem=left;
                for(int k=0;k<rest && rem>=1;++k)rem/=p;
                if(rem<s.large[0])break;
            } else if(rest*idx[j]+firstBig>room)break;
            ans+=mixed(rest-1,j,room-idx[j],left/p,distinct+(depth==0 || j!=start),depth+1);
        }
        return ans;
    }
    U highS2() const {
        U value=0;
        for(int j=2;j<=5;++j){
            value+=pure(j,0,K-(mode<0?j:0),x,0,0);
            if(j<=3)value+=mixed(j,0,K-(mode<0?j+1:0),x,0,0);
        }
        return value;
    }
    U pairs() const {
        U value=0;
        auto end=s.large.end();
        for(auto it=s.large.begin();it!=end;++it) {
            U p=*it;
            U hi=mode==0 ? std::min(s.cap,x/p) : grid.last(K-grid.bucket(p,mode)-(mode<0?2:0),s.cap,mode);
            if(hi<p)break;
            end=std::upper_bound(it,end,hi);
            value+=end-it;
        }
        return value;
    }
};

using Wide = __int128;
Wide floor_div(Wide n,Wide d) {return n/d-(n%d<0);}
Wide ceil_div(Wide n,Wide d) {return -floor_div(-n,d);}
struct Query {U q; int point, side, weight;};

int main(int argc,char**argv) {
    if(argc<4) return 2;
    I density=std::stoll(argv[1]);
    std::string flag=argv[2];
    bool oddLabels=flag=="--odd-labels";
    bool integer=oddLabels || (flag=="--slabs" || flag=="--slabs-pad2");
    bool rational=integer || flag=="--rational";
    Grid grid{density,integer?0:rational?std::log1p(1.0L/density):1.0L/density};
    if(oddLabels)grid.loadExact(argv[3]);
    else if(integer){grid.load(argv[3]); grid.useTwo=(flag=="--slabs-pad2");}
    std::vector<U> xs;
    for(int i=integer?4:rational?3:2;i<argc;++i){
        const std::string item=argv[i];
        const U n=std::stoull(item);
        xs.push_back(n);
        if(oddLabels){
            const auto colon=item.find(':');
            if(colon==std::string::npos)throw std::invalid_argument("missing anchor index");
            grid.anchors[n]=std::stoll(item.substr(colon+1));
        }
    }
    if(xs.empty()) return 2;
    U top=*std::max_element(xs.begin(),xs.end());
    assert(grid.Q>=2048 && top<=1000000000000ULL);
    auto start=std::chrono::steady_clock::now();
    Sieve s(top/(y+1));
    std::vector<std::vector<I>> rough(xs.size(),std::vector<I>(3));
    for(U p:s.primes) if(cut<p && p<=t) {
        std::vector<Query> queries;
        for(U m=y/p+1;m<=y;++m) if(p<s.factor(m) && s.mu[m]) {
            U d=p*m;
            I lowLabel=grid.bucket(d,1), highLabel=grid.bucket(d,-1);
            for(unsigned i=0;i<xs.size();++i) {
                I k=grid.anchor(xs[i]);
                for(int side=-1;side<=1;side++){
                    // Negative contributions reverse the side of the geometric bracket.
                    I dir=side*(-s.mu[m]);
                    U q=side==0 ? xs[i]/d : grid.last(k-(dir<0?highLabel+2:lowLabel),s.cap,dir);
                    queries.push_back({q,(int)i,side+1,-s.mu[m]});
                }
            }
        }
        std::sort(queries.begin(),queries.end(),[](auto a,auto b){return a.q<b.q;});
        U z=1,rank=0;
        for(auto q:queries) {
            for(;z<=q.q;z+=2) if(s.factor(z)>=p) ++rank;
            rough[q.point][q.side]+=q.weight*(I)rank;
        }
    }
    U wheel[211]={};
    constexpr I period=210,mass=48;
    I emin=0,emax=0;
    for(int z=1;z<=210;++z) {
        wheel[z]=wheel[z-1]+(std::gcd(z,210)==1);
        I e=period*(I)wheel[z]-mass*z;
        emin=std::min(emin,e);emax=std::max(emax,e);
    }
    const Wide scale=Wide(1)<<64;
    Wide loSlope=0,hiSlope=0;
    I terms=0;
    for(U m=1;m<=y;++m) if(s.factor(m)>cut && s.mu[m]) {
        loSlope+=floor_div(scale*s.mu[m],m);
        hiSlope+=ceil_div(scale*s.mu[m],m);
        ++terms;
    }
    std::cout<<"x,density,side,ordinary,small_stages,merged_stages,semiprimes,pi_bound\n";
    for(unsigned i=0;i<xs.size();++i) for(int side=-1;side<=1;++side) {
        U x=xs[i];
        const Wide error=scale*terms*std::max(-emin+mass,emax);
        I ordinary=0;
        for(U m=1;m<=y;++m) if(s.factor(m)>cut && s.mu[m]) {
            U q=x/m;
            ordinary+=s.mu[m]*(I)(q/period*mass+wheel[q%period]);

        }
        I s1=side<0?I(ceil_div(mass*Wide(x)*loSlope-error,scale*period)):
             side>0?I(floor_div(mass*Wide(x)*hiSlope+error,scale*period)):ordinary;
        Multisets positive(s,grid,x,side), negative(s,grid,x,-side);
        I s2=positive.highS2(), p2=negative.pairs();
        I total=(I)s.primes.size()-1+s1+rough[i][side+1]+s2-p2;
        std::cout<<x<<','<<grid.Q<<','<<side<<','<<s1<<','<<rough[i][side+1]<<','<<s2
                 <<','<<p2<<','<<total<<'\n'<<std::flush;
    }
    std::cerr<<"grid="<<(integer?flag:rational?"1+1/Q":"exp(1/Q)")<<" reduced_cap="<<s.cap<<" seconds="<<
      std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<'\n';
}
