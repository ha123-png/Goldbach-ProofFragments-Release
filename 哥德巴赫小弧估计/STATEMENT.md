# 谱能量问题的精确陈述

## 谱与积分区域

记 $e(t)=\exp(2\pi it)$，所有对数除 $\log_2$ 外均为自然对数。对正整数 $n$，定义
$$
F_n(t)=\sum_{\substack{p\le n,\ p\ \mathrm{prime}\\p^3>n}}(\log p)e(pt),\qquad V_n(t)=|F_n(t)|^2.
$$
大素数的截断 $p^3>n$ 与上端 $p\le n$ 同时用于后面的素数对相关。

令 $k=\max(1,\lfloor(\log_2 n)/2\rfloor)$、$Q=\lfloor\log_2(n+2)\rfloor^2$。定义 $K_n(t)=k^{-1}\sum_{j=1}^k\cos(2\pi\,2^jt)$。对于整数 $R\ge 1$，用
$$
\mathcal M_n(R)=
\bigcup_{q=1}^{R}\;\bigcup_{\substack{0\le a\le q\\ \gcd(a,q)=1}}
  \left\{t:\left|t-\frac aq\right|\le\frac{R}{qn}\right\}
$$
表示有理弧族。两组原条件分别排除 $\mathcal M_n(Q)$ 和 $\mathcal M_n(Q^2)$。前一族包含于后一族，写出两组可直接对应 Lean 定义。积分区域和目标为
$$
\begin{aligned}
E_n&=\{t\in[0,1]:K_n(t)>1/2,\ V_n(t)>n(1+\log n)^4\}
       \setminus\bigl(\mathcal M_n(Q)\cup\mathcal M_n(Q^2)\bigr),\\
A_n&=\int_{E_n}V_n(t)\,dt,\qquad
\exists n_0\ \forall n\ge n_0,\quad 6\mid n\ \Longrightarrow\ A_n\le n/2304 .
\end{aligned}
$$
积分对 Lebesgue 测度。两个筛选门槛都是严格不等式，有理弧的边界计入排除集。[积分定义与 Lean 目标](lean/FrozenGeometricTest.lean) · [最终余量的 Lean 接口](lean/FrozenGeometricPrimeDeviation.lean)

## 已证的双向归约

设 $U_n$ 由 $E_n$ 去掉谱值门槛，再扣除一片已获 $o(n)$ 能量界的加宽有理壳层得到。用 $B_n=\#\{m\in\{0,\ldots,n\}:m^3>n\}$ 表示保留整数的个数，定义
$$
\begin{aligned}
C_n(h)&=\sum_{\substack{p,p+h\ \mathrm{prime}\\p^3>n,\ p+h\le n}}
                \log p\log(p+h),\\
\mathfrak S(h)&=\sum_{q\ge1}\frac{\mu(q)^2}{\varphi(q)^2}c_q(h),
\qquad
c_q(h)=\sum_{\substack{0\le a<q\\ \gcd(a,q)=1}}e(ah/q),\\
D_n&=2\sum_{h=1}^n\bigl(C_n(h)-(B_n-h)_+\mathfrak S(h)\bigr)
                  \int_{U_n}\cos(2\pi ht)\,dt .
\end{aligned}
$$
这里 $(x)_+=\max(x,0)$，$\mu,\varphi$ 分别为 Möbius 函数与欧拉函数。余弦积分是指示函数 $1_{U_n}$ 的 Fourier 系数实部，因子 $2$ 来自正负差的配对。这个模型采用保留整数区间的重叠长度 $B_n-h$，与素数截断端点一致。

已在 Lean 证明，对任意固定 $\varepsilon>0$，充分大的 $n$ 满足 $|A_n-D_n|\le\varepsilon n$。这条无条件结果适用于所有充分大的整数。要得出所需的六倍数结论，只须另证某个固定 $\delta>0$ 下 $D_n\le(1/2304-\delta)n$，适用范围仍为所有充分大的 $6\mid n$。**这项带符号的估计尚未建立。**[加宽有理壳](lean/WideSmallRationalShell.lean) · [模型质量](lean/FrozenGeometricPairModel.lean) · [双向比较及充分条件](lean/FrozenGeometricPrimeDeviation.lean)
