// Produce the unique common rational bucket for each odd reduced integer.
// The 94-fraction-bit sweep is periodically restarted with a 112-bit enclosure.
#include <algorithm>
#include <bit>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Wide=unsigned __int128;

using U=std::uint64_t;

Wide limbs(U low,U high){return (Wide(high)<<64)+low;}

int main(int argc,char**argv) {
    if(argc!=5)return 2;
    const auto stamp=std::chrono::steady_clock::now();
    const unsigned shift=std::stoul(argv[1]);
    const U cap=std::stoull(argv[2]),q=U(1)<<shift;
    if(shift>24 || shift<10 || cap>100000000)throw std::invalid_argument("reduced range");
    std::ofstream out(argv[3],std::ios::binary);
    std::ifstream checkpoints(argv[4],std::ios::binary);
    const Wide scale=Wide(1)<<94;
    Wide lo=scale,hi=scale;
    U n=1,refined=0,restarts=0;
    unsigned k=0;
    std::vector<std::uint32_t> buffer;
    buffer.reserve(1<<16);
    while(n<=cap) {
        ++k;
        if((k%131072)==0){
            std::array<U,4> row{};
            checkpoints.read(reinterpret_cast<char*>(row.data()),sizeof(row));
            if(!checkpoints)throw std::runtime_error("missing arithmetic restart");
            lo=limbs(row[0],row[1]);
            hi=limbs(row[2],row[3]);
            ++restarts;
        } else {
            lo+=lo>>shift;
            hi+=(hi+q-1)>>shift;
        }
        // Largest integer strictly below the geometric edge.
        U last=(lo-1)>>94;
        if(last!=U((hi-1)>>94))throw std::runtime_error("ambiguous edge "+std::to_string(k));
        last=std::min(last,cap);
        for(;n<=last;n+=2){
            buffer.push_back(k-1);
            if(buffer.size()==buffer.capacity()){
                out.write(reinterpret_cast<const char*>(buffer.data()),buffer.size()*sizeof(buffer[0]));
                buffer.clear();
            }
        }
    }
    out.write(reinterpret_cast<const char*>(buffer.data()),buffer.size()*sizeof(buffer[0]));
    if(!out)throw std::runtime_error("output failed");
    std::cout<<"{\"density\":"<<q<<",\"reduced_cap\":"<<cap<<",\"last_edge\":"<<k
      <<",\"restarts\":"<<restarts<<",\"refinements\":"<<refined
      <<",\"seconds\":"<<std::chrono::duration<double>(std::chrono::steady_clock::now()-stamp).count()<<"}\n";
}

