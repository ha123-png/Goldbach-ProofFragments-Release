# 二次素数指数和的 Fejér 方差

令 f(n) 在 x<n≤2x 且 n²+1 为素数时等于 log(n²+1)·exp(2πi(n²+1)θ)，其余取零。对正整数 R，从 1−R 到 2x 逐一平移窗口；每个窗口取 R 个连续整数的系数和，区间外的项按零处理。

[QuadraticPrimeFejer.lean](QuadraticPrimeFejer.lean) 证明，若 S=Σf(n)，每个窗和减去共同均值 R·S/(2x+R) 后的模平方总和除以 R，恰等于 Fejér 二次型减去 R·|S|²/(2x+R)。二次型对每对下标的权重为 max(0,1−|k−l|/R)，因此右端差值非负，给出 S 的模平方上界。

[QuadraticPrimeFejerMangoldt.lean](QuadraticPrimeFejerMangoldt.lean) 再证明区间上的系数可写成 Λ(n²+1)·exp(2πi(n²+1)θ)。两份文件各有标准公理审计。复编需另外取得固定版本的精确支撑依赖。这些有限恒等式把问题化为控制二次型，尚未给出 n²+1 为素数的无穷性结论。[主模块审计](verification/QuadraticPrimeFejer.log) · [Mangoldt 模块审计](verification/QuadraticPrimeFejerMangoldt.log) · [Lean 复现说明](../../研究札记/窗口引理的Lean复现.md#lean-复现)
