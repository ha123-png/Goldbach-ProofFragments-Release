# 有限滑动窗口的 Fejér 方差

令 f 支撑在整数 0 到 n，区间外取零。宽度 R>0 的窗口是从整数起点 b 到 b+R−1 的 R 个整数，起点从 1−R 取到 n。两端的截断窗口均计入，即使 R 超过序列长度也是如此。每一对下标 k、l 同时落在 max(0,R−|k−l|) 个窗口中。比如 n=3、R=3 时，下标 1 与 3 只在起点 1 的窗口同时出现。

[TeamFiniteFejerWindows.lean](lean/TeamFiniteFejerWindows.lean) 用这个计数证明，Fejér 的三角加权二重和等于对每个窗口取二重和、再对所有窗口求和并除以 R 的结果。对于实系数或复系数，去掉窗和的共同均值后得到恰等的方差公式。由方差非负，得到 Fejér 二次型至少为整个序列和的模平方乘 R/(n+R)。

对系数逐项乘以频率相位，就得到任意实频率处的傅里叶平方模上界。两个独立检查文件分别复核傅里叶推论和端点、单项及超宽窗口约定。[傅里叶检查](verification/FourierAudit.lean) · [窗口边界检查](verification/WindowBoundary.lean)

[Lean 核验记录](verification/summary.log)列出五项声明的标准公理。记录对应拆出单独模块前的源码，当前模块保留同一组证明。该扩展也提交至原工具库。[公开 PR #209](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/209)

在本目录运行 `python -B verification/check_exact.py` 可用 Python 3 标准库复算 4,490 个高斯整数系数的窗口用例。Lean 重编另需固定版本的外部依赖。[复现说明](../../研究札记/窗口引理的Lean复现.md#lean-复现)
