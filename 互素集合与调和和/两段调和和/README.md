# Erdős #288 的分母配对与端点尺度

[PrimeWindow.lean](PrimeWindow.lean) 形式化了两段倒数和为整数时的分母约束。HarmonicIntervals.equal_denominators 说明两部分的既约分母相等。当第二段只有一个分母时，singleton_partner 确定其分母，singleton_prime_product 给出互不相同的唯一倍数素因子的乘积整除条件，singleton_window_product 将其特化到区间内大于右端一半的素数。square_divides_partner_add_prime 与 interval_partner 处理素数 p 在第一段唯一配到第二段中唯一倍数 y 的情形，并推出 p² 整除 y+p。区间版本要求第一段包含 p 且右端小于 2p，第二段包含该倍数且跨度小于 p。

[两段端点的尺度归约](两段端点的尺度归约.md)把配对同余与素数定理、最小公倍数计数、整数除差结合。纸面结论为任意无界解列最终满足 d>b^A，对每个固定 A 成立。它排除固定多项式尺度内的无界解列。Erdős #288 问满足整数和的两段区间是否只有有限多对。超多项式分离的区间对仍待排除。[Erdős 原题讨论](https://www.erdosproblems.com/forum/thread/288)

[本地 Lean 公理审计](verification/PrimeWindow.log)覆盖 singleton_partner、singleton_prime_product、singleton_window_product 和 interval_partner。端点尺度估计为纸面推导。该模块仅导入 Mathlib，按 [Lean 复现说明](../../研究札记/窗口引理的Lean复现.md#lean-复现)即可构建。
