# 固定有理点、二次幂和短阶分母的真素数能量

令 $L=1+\log n$、$W=\lfloor\log_2(n+2)\rfloor^4$、$\ell=\max(1,\lfloor(\log_2 n)/2\rfloor)$，记 $P_\ell(t)=\sum_{i=1}^{\ell}\cos(2\pi\,2^it)$。设 $\Omega_n$ 为 $[0,1]$ 上 $P_\ell>\ell/2$ 且避开指定排除弧的集合。排除半宽为 $W/(qn)$，取一切不超过 $W$ 的正分母和既约分子。这组弧包含题面原始的小排除弧。真截断素数谱为

$$
 T_n(t)=\sum_{p\le n,\ p^3>n}\log p\,e(pt),\qquad e(x)=e^{2\pi ix}.
$$

目标积分继续要求 $|T_n|^2>nL^4$。下文的上界除注明外适用于全高度能量。

## 固定有理点的真截断素数谱

设 $\Theta_n=\sum_{p\le n}\log p\,e(pt)$，$D_{n+1}(\beta)=\sum_{j=0}^n e(j\beta)$。既约分子处的模型是 $M_{q,a}(\beta)=(\mu(q)/\varphi(q))D_{n+1}(\beta)$。去掉小素数前缀在整圆的平方积分至多 $n^{1/3}L^2$，这一项在弧并集上只计一次。

可以无条件得到对数幂模数范围内的任意对数次均方节省。取固定 $K,B\ge0$ 和 $4/9<\alpha<1$，在锁定库 `BeaumontSmallModuliPolylog.totalError_bound` 取 $Q=\lceil L^K\rceil$、$h=\lfloor n^\alpha/12\rfloor$、$\delta=n^{-\alpha}$。取整数 $J>K$ 与 $A>3K+B+1$。因为 $\alpha>4/9>1/3$，最终有 $Q^2n^{4/9}\le h$、$n\le(2h)^3$、$Q\le(\log(2h))^J$，以及 $6h\delta\le1$。该定理的原式除以 $h^2/4$ 后给出

$$
 \operatorname{totalError}(n,Q,\delta)
 \ll Q^3 hL^2+Q^3n L^{1-A}+Q^2 nL^2/h^2
 \ll_{K,B,\alpha} n/L^B.
$$

这是所有模数、所有分子的共同半径真谱误差。取 $\alpha=1/2$ 时包含所有标准弧 $|\beta|\le1/(q\sqrt n)$。两个 $q=1$ 端点合并等于一个完整窗口。固定 $B>4$ 时，这个误差和删短前缀的误差都为 $o(n/W)$。取任意 $\alpha\in(4/9,1/2)$ 可以加宽。

对固定的既约 $a/q$，写 $q=2^v r$，其中 $r$ 为奇数。前 $\max(0,v-1)$ 个倍频项之后，中心上的余弦序列周期化。其极限平均 $\kappa_{q,a}$ 为模 $r$ 的乘二轨道上的余弦均值。这个平均不等于 $1/2$。对 $r=1$ 它为 1。若 $r>1$ 的均值等于有理数 $1/2$，则均值的所有 Galois 共轭相同。平均这些共轭给出 $\mu(r)/\varphi(r)$。当 $r=3$ 这个值是 $-1/2$，当奇数 $r\ge5$ 时至少有四个单位 $\pm1,\pm2$，所以绝对值至多 $1/4$。

标准弧内有 $\lvert P_\ell'\rvert\le 4\pi\sqrt n$，归一化均值的变化至多 $4\pi/(q\ell)$。因此当 $\kappa_{q,a}<1/2$ 时整个标准弧最终被余弦门槛去掉。下设 $\kappa_{q,a}>1/2$。取 $R_*=W^2/n$、$r_*=W/(qn)$。在 $|\beta|\le R_*$ 上，其他分母至多 $W$ 的排除弧不会相交。因为不同既约中心相距至少 $1/(qW)$，而 $R_*+W/n=o(1/(qW))$。对于内点 $0<a<q$，模型的两翼质量为

$$
 \int_{r_*<|\beta|\le R_*}|D_{n+1}(\beta)|^2\,d\beta
 =\frac1{\pi^2}\left(\frac1{r_*}-\frac1{R_*}\right)
   +O\left(\frac1{nr_*^2}+R_*\right).
$$

用 $1/\sin^2(\pi\beta)=1/(\pi^2\beta^2)+O(1)$ 替换分母，再以 $2\sin^2(\pi(n+1)\beta)=1-\cos(2\pi(n+1)\beta)$ 拆分。余弦项对 $\beta^{-2}$ 分部积分给出 $O(1/(nr_*^2))$。从 $R_*$ 到标准弧外缘的核质量为 $O(1/R_*)$。上一段的无条件均方和 Cauchy–Schwarz 允许把核模型换成 $T_n$。在窄翼中删去阈值以下的能量，损失至多 $2R_*nL^4$，同样为 $o(n/W)$。所以固定内点标准弧上的目标积分等于

$$
 \left[\frac{q}{\pi^2}\left(\frac{\mu(q)}{\varphi(q)}\right)^2+o(1)\right]\frac nW.
$$

两端的分母为 1，每端取该双侧公式的一半。半整数与零点、一点的合计为 $(3/\pi^2+o(1))n/W$。这对所有充分大的 $n$ 成立，因而也对 6 的倍数成立。三处确有超过能级的频率，合计是 $o(n)$。对任意固定 $K,B$，分母 $4\le q=2^v\le L^K$ 的主项精确消失，连同均方界给出它们半宽 $n^{-\alpha}$ 的弧并集全高度真能量 $O(n/L^B)$。

该部分复用锁定文件 `BeaumontOneSidedHoleCluster.lean` 的 `totalError_bound` 与 `additiveModel_eq_unitMean`，以及 [小分母外层审计](小分母外层审计.md) 的核尾计算。两翼的新结论使用该无条件输入，替代旧计算中的 GRH 残差估计。

## 较大的二次幂和很短周期分母的无条件预算

用已核验的半高包矩证书，取 $\theta=13/20$、$\rho=835023/10^6$。对每个 $m$ 有

$$
 \int_0^1 \exp(\theta(P_m(t)-m/2))\,dt\le 2\rho^m.
$$

此处 $P_m$ 按与 $P_\ell$ 相同的下标从 1 起。给定分母 $q$，取 $m=\min(\ell,\lfloor\log_2q\rfloor-1)$。考虑半宽 $R_q=\min(1/(q\sqrt n),1/q^2)$ 的弧。在任何接触半高包的中心，导数估计和末尾 $\ell-m$ 项各自至多 1 给出

$$
 P_m(a/q)>m-\ell/2-4\pi/q.
$$

在完整 $q$ 格点平均上应用 Chernoff。把中心 $a/q$ 和 $[a/q,(a+1)/q]$ 配对。因 $\lvert P'_m\rvert\le 2\pi\,2^{m+1}\le2\pi q$，网格指数平均至多连续指数平均的 $e^{2\pi\theta}$ 倍。故所选中心比例至多 $C\rho^m e^{\theta(\ell-m)/2}$。这一步对任意 $q$ 成立。

若 $n^{23/50}\le q\le\sqrt n$，则 $m\ge(23/50)\log_2 n-2$ 与 $\ell-m\le(1/25)\log_2 n+2$。严格有 $-\log_2\rho>13/50$，可直接核验整数式 $2^{13}835023^{50}<10^{300}$。又 $\log 2>69/100$，可由 $2\sum_{j=0}^2(1/3)^{2j+1}/(2j+1)$ 下界验证。于是选中比例 $\ll n^{-1007/10000}$，因为

$$
 \frac{23\cdot13}{50^2}-\frac{13}{690}>\frac{1007}{10000}.
$$

锁定库的 Vaughan 估计在这里给 $|T_n|\ll L^4(n/\sqrt q+n^{4/5}+\sqrt{nq})\ll L^4n^{4/5}$。把 Mangoldt 权改成指定真素数权的点态代价为 $O(\sqrt n L^2+n^{1/3}L)$，可被吸收。这里 $q\le n$，$R_q\le1/q^2$ 符合源码前提。用中心个数乘双侧半宽 $2R_q$，每个分母的半高包能量至多

$$
 C L^8n^{8/5-1/2-1007/10000}=C L^8n^{9993/10000}.
$$

若 $\sqrt n<q\le n$，则 $m\ge\ell-1$，故选中比例 $\ll n^{-13/100}$。此时 $R_q=1/q^2$。Vaughan 的三项平方分别乘 $C n^{-13/100}/q$，得到每个分母能量 $O(L^8n^{97/100})$。因此对于 $n^{23/50}\le q\le n$ 的全部二次幂，总量 $O(L^9n^{9993/10000})=o(n)$。更大的半宽 $1/(q\sqrt n)$ 在 $q>\sqrt n$ 时不满足这里使用的 Vaughan 逼近前提。

同一论证可允许任何 $n^{o(1)}$ 个分母。固定 $0<\varepsilon<1$，若要求 $\operatorname{ord}_{q_{\rm odd}}(2)\le L(\log L)^{1-\varepsilon}$，则这样的 $q\le n$ 确实只有 $n^{o(1)}$ 个。每个奇部分整除某个 $2^k-1$。对 $N\le2^k$，素因子 $p\le\sqrt k$ 的因子数贡献至多 $(k+1)^{\sqrt k}$。大素因子重数和至多 $2k\log2/\log k$，用 $e+1\le2^e$ 得到 $\tau(N)\le\exp(O(k/\log(k+2)))$。对所许 $k$ 求和，再付 $O(L)$ 个二次幂指数，仍为 $n^{o(1)}$。对纯二次幂约定奇部分的阶为 1。由此在上述 $q\ge n^{23/50}$ 窗内也无条件排除这些短周期分母。介于对数幂和 $n^{23/50}$ 的分母未被这两项无条件估计全覆盖。

解析输入所在锁定文件为 `Taske09c851025b79efb44eed763.lean` 的 `moment`、`rate_with_tilt`，以及 `UnconditionalMinorFiveSixths.lean` 的 `eventually_vonMangoldt_sum_log_bound`。Vaughan 估计以 $\Lambda$ 和整型分子陈述。原式的 $a$ 可由既约自然数分子转换，误差项由上述修正吸收。

### 中间分母的较窄弧

固定 $0<\varepsilon<1/4$，令 $n^{1/4+\varepsilon}\le q\le\sqrt n$，改取 $R=1/(qn^{3/5})$。这样的弧仍满足前述导数与格点界。把连续指数矩改用 $\int_0^1 e^{\theta P_m}\le(\cosh\theta)^m\le e^{m\theta^2/2}$，这可沿倍增映射的两原像逐项积分。实际半高条件要求 $P_m(a/q)\ge \varepsilon\log_2 n-O(1)$。这里取 $\theta=\varepsilon$，用 $m\le(\log_2 n)/2$ 和相同的格点配对，可得选中中心比例 $\ll_\varepsilon n^{-3\varepsilon^2/(4\log 2)}$。

在 $|\beta|\le\min(R,1/n)$ 用原来的分母 $q$ 和 Vaughan 估计。三个平方项乘 $q$ 倍的半宽后，分别付至多 $n$、$n^{8/5}qR=n$ 和 $nq^2R\le n^{9/10}$，统一再乘 $O(L^8)$。

如果 $1/n<|\beta|\le R$，置 $D=1/(q|\beta|)$，使 $n^{3/5}\le D\le n/q$。令整数 $q'\in(D-q,D]$ 满足 $a q'\equiv-\operatorname{sgn}(\beta)\pmod q$，并令 $q a'-a q'=\operatorname{sgn}(\beta)$。这给出既约的 $a'/q'$，且 $D/2\le q'\le D\le n$。误差为

$$
 \left|\frac aq+\beta-\frac{a'}{q'}\right|
 =\frac{D-q'}{qDq'}\le \frac{1}{Dq'}\le\frac1{(q')^2}.
$$

将分母 $q'$ 代入 Vaughan 三项，平方后依次以 $O(n^2q|\beta|)$、$O(n^{8/5})$、$O(n/(q|\beta|))$ 估计。把它们沿 $1/n<|\beta|\le R$ 积分并乘 $q$，分别得到 $O(n^{4/5})$、$O(n)$、$O(nL)$。所以每个分母在选中中心的实际能量至多 $O_\varepsilon(L^9 n^{1-3\varepsilon^2/(4\log 2)})$。求和可允许 $n^{o(1)}$ 个分母，包括全部二次幂和上节的很短阶族。这里边缘用了不同的有理逼近，半宽仍严格小于标准半宽。

### 一个完整高包弧的检验

取 $q=2^{\lfloor\log_2 n/3\rfloor}$、$a=1$。当 $n$ 足够大时有 $q>W$。对 $i<v=\log_2q$，用 $1-\cos(2\pi\,2^{i-v})\le2\pi^2 4^{i-v}$；从 $i=v$ 起，各项都为 1。因此 $P_\ell(1/q)\ge\ell-2\pi^2/3$。整个标准弧上的损失至多 $4\pi/q$。该弧也全在指定排除弧之外，因为对每个 $q'\le W$，中心间距至少 $1/(qq')$，而两项半宽之和乘 $qq'$ 至多 $Wq/n+q'/\sqrt n=o(1)$。

在这个例子中，只需积分单个中心。前小节的替代逼近仍适用于完整标准弧，因为 $D\ge\sqrt n\ge2q$。按相同的三项积分支付并省去乘 $q$ 的计数，得到 $O(n^{11/10}L^9/q)=o(n)$ 的无条件真素数能量上界。此处首项用 $n^2qR^2=n/q$，中项用 $n^{8/5}R=n^{11/10}/q$，末项用 $(n/q)\log(nR)$，内段 $|\beta|\le1/n$ 的三项分别不超过 $n/q$、$n^{3/5}$ 和 $q$。又因 $q$ 是至少 4 的二次幂，单位均匀模型精确消失。每个奇剩余类与加上 $q/2$ 的奇剩余类成对，两个加性相位互为相反数。这个例子的高包相位对应整个标准弧，却没有素数主项可据此累积常数级能量。

## Dirichlet GRH 下的加宽覆盖

 [AllRadiusPrimeResidueEnergy](../lean/AllRadiusPrimeResidueEnergy.lean) 给全分子误差不超过 $C r_q q n L^4$，适用于 $q\le n$ 和 $0\le r_q\le1/48$。二次幂 $q\ge4$ 的模型为零。取 $r_q=1/(q L^{5+\eta})$ 且固定 $\eta>0$，对 $O(L)$ 个二次幂求和并作前缀修正，得真谱能量

$$
 O(n/L^\eta+n^{1/3}L^2)=o(n).
$$

因此即使半高包在某些二次幂中心高度接近 1，超过 $W$ 到 $n$ 的全部此类分母也不能在这些弧上给出渐近反例。该半径包含所有 $q\le n$ 的标准半宽 $1/(q\sqrt n)$，并留有固定对数次的加宽余量。

更广泛地，固定 $K\ge0$，取 $r_q=L^K/[q\max(q,\sqrt n)]$。允许短阶条件 $\operatorname{ord}_{q_{\rm odd}}(2)\le\exp(\log n/(\log\log n)^2)$。 [真谱转移与短阶预算](真谱转移与短阶预算.md) 的 Rankin 论证，在每个 $\sqrt n\le X\le n$ 给满足该全局短阶条件的 $q\le X$ 的数量 $O_B(X/L^B)$，其中 $B>0$ 任取。证明取 $M=\lfloor\exp(\log n/(\log\log n)^2)\rfloor$，大素因子分界 $Y=\lceil(M^2+1)L^{B+2}\rceil$。因 $\log X\ge\tfrac12\log n$，其平滑数指数中的 $\log X/\log Y$ 仍下界为正的常数乘 $(\log\log n)^2$，压过 Euler 乘积的 $O(\log\log Y)$ 损失。

对 $q\le\sqrt n$ 的均方残差总量 $O(nL^{K+4-B})$。对 $q>\sqrt n$，逐二倍壳的 $\sum 1/q\ll L^{-B}$，残差总量 $O(nL^{K+5-B})$。模型部分无需 GRH。对 $q\le\sqrt W$，指定排除给每个模型有理点的核尾 $O(qn/W)$，求和后 $O(n\log(2W)/\sqrt W)$。对 $q>\sqrt W$， [RamanujanModelTail](../lean/RamanujanModelTail.lean#L283) 的 `shifted_ramanujan_model_tail_le` 给任意半宽不超过 $1/2$ 的全部模型能量 $O(n(\sqrt W)^{-1/24000})$，统一覆盖 $q\le n$ 和所选分子。全部是 $o(n)$。

## 核验范围

上述拼接是纸面推导。引用的 Lean 估计各自已有源码和本地核验记录。这份审计没有重编，也没有得到目标命题的证明或反例。无回返、长阶的几何核仍然存在，其测度下界尚未给出其中实际 $|T_n|^2$ 超过指定阈值且总积分达到 $n/2304$ 的下界。任何尝试用这类核反驳命题都需要独立的实际素数谱估计。
