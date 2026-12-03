# 分段筛与有向取整的全区间验证

要对每个整数 $10^{10}<n\le10^{12}$ 证明严格倒数和下界，逐个重算 $\sum_{p<n}1/p$ 会反复遍历同一批素数。这里用分段素数计数构造公共左前缀，再以一个比较覆盖一个整数区间。一次有记录的 C++ 运行覆盖 990,000,000,000 个整数。5,416,858 个比较区间中，最小余量是 $71914626360/2^{60}\approx6.2376\times10^{-8}$，出现在 $[717162635264,717163315199]$。已有记录显示比较器退出码为 0，耗时 40.61 秒。筛表生成另行运行。[数值证据](数值证据.json)

## 怎样让一个比较覆盖许多整数

若半开筛块 $[a,b)$ 内有 $c$ 个素数，每个 $p$ 至多为 $b-1$，因此该块对倒数和的贡献至少为 $c/(b-1)$。取尺度 $Q=2^{60}$，累加 $\lfloor Qc/(b-1)\rfloor$ 得到定点下界。怎样数素数和怎样取整可以分别核对。比较器先独立枚举筛表前缀，与筛表的前缀块逐块对照，并计算严格左前缀逆和。

对待检区间 $[u,v]$，每个 $n$ 的严格和至少为 $\sum_{p<u}1/p$。因此整个区间只需比较这一个左端下界与解析项在 $v$ 的有向上界。具体地，$\log\log n$ 的上界沿 $\log$ 复合传播。正误差项 $2964\cdot10^{-9}/\log n$ 向下取整，再从右端减去。例如上面最窄余量所在区间含 679,936 个整数，检查使用 $717162635264$ 之前的累加值，因而不会在左端误计素数 $p=n$。

## Lean 证明的接口

- **mertensConstant_le_finite** 与 **mertensConstant_le_scaled** 从调和和的欧拉常数上界以及有限 Taylor 项给出 $M$ 的上界。**frozen_lower_of_cells** 给定整数覆盖、各格的严格左前缀下界及解析上界时，推出每个被覆盖整数的目标下界。它只依赖 Mathlib。[常数与覆盖归约](lean/DirectCells.lean)
- **square_tail_budget_of_tail** 假定有明确的有限平方倒数尾界，推出对每个整数 $10^{10}\le n\le10^{12}$ 的严格端点预算，包括 $1/n$ 费用。数值阈值与证书出处单列。改写成独立条件前提后的文件已通过 Lean 4.36.0 源码检查。[发布版核验](../../新增结果复核.json) [独立条件推论与上游](平方尾和条件推论.md) · [Lean 源码](lean/RangeBudget.lean)
- **strict_from_inclusive** 假定对所有实数 $x\in[2,H]$ 已有 $\log\log x+M\le\sum_{p\le x}1/p$。对任意整数 $3\le n\le H$，取 $x\uparrow n$，得到同一常数下的 $\log\log n+M\le\sum_{p<n}1/p$。例如 $x\in(10,11)$ 时，含端点和始终排除 $11$。[严格端点转移](lean/StrictFromInclusive.lean) · [Lean 核验摘录](Lean核验摘录.json)

这些 Lean 接口精确规定了要验证的输入。已有全段数值来自 C++ 筛表和比较器，实际各筛格尚无对应的逐格 Lean 证书。

## 筛表格式与重建

重建产物名为 **prime-counts-8192.u32**。索引 $i$ 从零起，对应
$$
[1048576+8192i,\ \min(1048576+8192(i+1),10^{12}+1))
$$
中素数的个数。每个计数是四字节、无头、小端序无符号整数。共 122,070,185 块，末块宽 4097，总大小 488,280,740 字节。已有 SHA‑256 为 **819a877428636c83e2f4af1686507ef2fdaa5a7f589ac8d19a4ccf04457e4c40**。Python 独立分段筛另外抽查了 99 个区间中的 6,336 个块。

在 Linux 或 WSL 中用 C++20、Python 和固定版本 primesieve v12.9 重建。令 **PRIME_BINS_CACHE** 为输出目录，**src** 为含下列脚本的目录，两个变量均用绝对路径。程序先验证上游归档的 SHA‑256，再编译筛分生成器并写出筛表。已有筛表时，给重建脚本传入 **--verify-existing** 即可核对表。筛表及中间分片需要额外磁盘空间。[primesieve v12.9](https://codeload.github.com/kimwalisch/primesieve/tar.gz/refs/tags/v12.9)

    export PRIME_BINS_CACHE
    mkdir -p "$PRIME_BINS_CACHE"
    bash "$src/replay-prime-bins.sh"
    cd "$PRIME_BINS_CACHE"
    sieve=prime-bins-replay-build/primesieve-12.9
    g++ -std=c++20 -O3 -march=native -Wall -Wextra -pthread -I"$sieve/include" -I"$sieve/src" \
      "$src/mertens_direct.cpp" "$sieve"/src/{api,CountPrintPrimes,CpuInfo,Erat,EratSmall,EratMedium,EratBig,iterator,IteratorHelper,LookupTables,MemoryPool,PrimeGenerator,nthPrime,ParallelSieve,popcount,PreSieve,PrimeSieveClass,RiemannR,SievingPrimes}.cpp \
      -o mertens_direct
    ./mertens_direct prime-counts-8192.u32
    python3 "$src/check_bin_samples.py" prime-counts-8192.u32

[筛表生成脚本](replay-prime-bins.sh) · [分片与合并](run-prime-bins.py) · [分段筛](prime_bins.cpp) · [比较器](mertens_direct.cpp) · [独立抽检](check_bin_samples.py)
