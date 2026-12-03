# Erdős #1210：由短区间计数控制倒数和

对整数 n 及两两互素集合 A⊆{1,…,n−1}，考虑 Σ_{a∈A}1/(n−a)。问题是它是否总能以 Σ_{p<n}1/p 加同一绝对常数为上界，第二个和取遍素数。[Erdős 原题](https://www.erdosproblems.com/1210)

对 1≤m<n−1，长度 m 的窗口是紧靠 n 左侧的整数区间 [n−m,n)。这里的「超额」指该窗口内属于 A 的整数个数减去不超过 m 的素数个数 π(m)。如果存在一列非负数 e(m)，满足 Σe(m)<∞，并对所有 A、n 及上述 m 一致地将超额控制在 m(m+1)e(m) 以下，则所求常数可取 1+Σe(m)。

[WindowEnvelopeTransfer.lean](WindowEnvelopeTransfer.lean) 以权重 1/m−1/(m+1) 逐层累加窗口计数。`reciprocal_sum_eq_windows` 给出倒数和的精确分解，`parent_of_window_envelope` 据此形式化上述条件结论。仍需证明对任意窗宽都成立的可求和上界。

该文件仅依赖 Mathlib。已有审计列出的依赖为标准公理。[Lean 公理审计](verification/WindowEnvelopeTransfer.log) · [Lean 复现说明](../../研究札记/窗口引理的Lean复现.md#lean-复现)
