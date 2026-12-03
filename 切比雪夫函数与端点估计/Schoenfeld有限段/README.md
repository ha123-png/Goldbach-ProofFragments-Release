# Schoenfeld 上界在 $1\le x<17$ 的有限段

设 $\psi(x)=\sum_{p^j\le x}\log p$。本页给出整个实区间 $1\le x<17$ 上 $\psi(x)<x$ 的直接证明。取 $n=\lfloor x\rfloor$，则 $1\le n\le16$。最小公倍数的素因子指数恰是各素数在 $n$ 以内的最高幂指数。因此

$$\psi(x)=\log\operatorname{lcm}(1,\ldots,n).$$

对 $n=1,\ldots,16$，整数复算给出 $10^n\operatorname{lcm}(1,\ldots,n)<27^n$。又有 $27/10<65/24<e$，其中 $65/24$ 是 $e$ 的 Taylor 级数截至四次项之和。因此

$$\psi(x)<n\log(27/10)<n\le x.$$

修正后的 Schoenfeld 式 (7.4) 在该段要求 $\psi(x)-x<x\epsilon_0(x)$。由于 $\epsilon_0(x)\ge0$，上式立即给出这条严格不等式；另一侧 $\theta(x)\le\psi(x)$ 来自素数幂权非负。这个有限段无需黎曼假设。区间 $x\ge17$ 由原外部解析结果处理。[两式的公开陈述](https://github.com/teorth/IEANTN/blob/def116f251d39307d8ebcabf13e02b2c9e50e60d/IEANTN/Nodes/Schoenfeld1976/v1/Conclusions.lean#L43-L67)

## 复算与形式化范围

在本目录运行脚本。它使用 Python 3 标准库逐项计算最小公倍数和两边的整数差值。实区间结论由上述取整论证得到。[整数复算脚本](check_finite.py)

```sh
python -B check_finite.py
```

[Lean 片段](SchoenfeldFinite.lean)形式化 $\psi(x)<x$，只导入 Mathlib。两条有限段证明原先作为较长证明的构件，在 Lean 4.36.0 和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 下通过编译。发布版的独立文件也已在 Lean 4.36.0 检查通过。顶层定理的公理输出为 `propext`、`Classical.choice`、`Quot.sound`。要检查它，先搭建相同版本的 Mathlib，再在该 Lean 项目中运行 `lake env lean -R <本专题目录> <本专题目录>/SchoenfeldFinite.lean`。[Lean 环境](../../研究札记/窗口引理的Lean复现.md#lean-复现) · [来源与散列](SOURCES.tsv)
