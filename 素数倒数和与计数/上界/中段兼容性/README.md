# Mertens 中段上界：端点、命名与导入

设 $P_{<}(x)=\sum_{p<x}1/p$，$P_{\le}(n)=\sum_{p\le n}1/p$。两种求和只在端点是素数时不同。例如 $P_{\le}(11)=P_{<}(11)+1/11$。在 Lean 中，严格实数和使用 $\operatorname{range}(\lceil x\rceil)$，含端点整数和使用 $\operatorname{range}(n+1)$。若从严格实数上界取 $x\downarrow n$，应取 $n<x<n+1$，这时和式含 $n$，解析上界则收敛到 $n$ 处的值。还需检查所用实数范围允许从右侧逼近。

本次核对始于一个复用问题：如何同时取得误差为 $2/(\sqrt x\log x)$ 的两个版本。固定提交中的 f8 模块给出 $\exp(10)<x\le10^{12}$ 的严格实数版，并公开了 **mertens_upper_int_22026**，适用于 $22026\le n<10^{12}$ 的含端点整数版。共同导入独立的 9f 整数版会引入 90 个同名公开声明，主要位于 **MertensMidUpper**。f598 与 9615 都导入 9f，经过它们仍会出现同样冲突。[限定名核对](声明碰撞.json) · [固定 f8 源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/dd27d5bf97f945fab3d4ec699911d4d0742a6a3c/lean/Conjectures/Cuts/Taskf8b359064b599a6e3ae676e9.lean)

## 为什么是 17 或 16 个依赖

固定 Abel 接口处理 $a<p\le b$ 的有限和。一次独立导入 f8 时，闭包中包括 f8 自身和 15 个传递依赖。加上 Abel 接口后得到 17 项。若在所需文件中复用 f8 的证明正文，保留其中 15 个社区依赖，则移除 f8 这一导入根后恰为 16 项。要保留正文原有的 **MertensMidUpper** 外层命名空间，否则可能与 Abel 接口中的 **GoldbachMertensSum** 和 **GoldbachMertensSmooth** 发生碰撞。[闭包对照](固定桥依赖计数.json) · [五个根的实测闭包](源码与依赖闭包.json) · [固定 Abel 接口](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3f1a969ed660999407c1f2d737be83ab9a5114f7/lean/Conjectures/Goldbach/MertensAbelBridge.lean)

可用固定提交的源码逐层复查顶部导入，排除平台内置模块后按规范模块名去重。检查声明冲突时，应在各个 namespace 和 section 的作用域中解析完整限定名。这里保存的是静态依赖与碰撞证据。按上述方式合并的完整证明还缺源码和内核核验。
