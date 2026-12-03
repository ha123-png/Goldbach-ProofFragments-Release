# 素数谱的研究笔记

目标是在所有充分大的六的倍数上，证明指定半高频率区域内的素数谱能量至多为 $n/2304$。[精确陈述](STATEMENT.md)给出素数截断、两组有理弧、谱值门槛和带符号算术余项的定义。

阅读可以从两个入口开始。

- [几何去壳与素数对偏差的双向归约](notes/从有理弧到素数对偏差.md)说明为何可更换积分域，并在同一测试域下比较真谱与模型。
- [素数对相关、位移平均与剩余算术项](notes/局部平均与正位移相关.md)介绍按素数差、分母和字符导子减少待估项的方法。

各笔记分列已核验的声明、纸面推导与待证假设。关于人工权的反例，只用来检验相应估计方法的前提。Lean 模块及核验状态见[总览](README.md)。

## 相关短窗估计的必要条件

- [平方根短窗的均方障碍](notes/平方根短窗的均方障碍.md)构造满足前缀分布和全域均方条件的人工权，其中整组二幂位移窗的权都为零。
- [差六素数对的必要性](notes/差六素数对的必要性.md)说明一个涉及三处素数性的短窗假设为何已经蕴含无穷多个固定差素数对。

## 指数矩、近根密度与基本估计

- [DyadicPrimeEnergyProjection](notes/DyadicPrimeEnergyProjection.txt)
- [DyadicShortPeriodBudget](notes/DyadicShortPeriodBudget.txt)
- [HalfPacketTransferOptimum](notes/HalfPacketTransferOptimum.txt)
- [LongOrderNoReturnBudget](notes/LongOrderNoReturnBudget.txt)
- [NearRootDyadicStepVariance](notes/NearRootDyadicStepVariance.txt)
- [NearRootPacketDensity](notes/NearRootPacketDensity.txt)
- [ReducedPrimeOfficialComparison](notes/ReducedPrimeOfficialComparison.txt)
- [固定有理点、二次幂和短阶分母的真素数能量](notes/TailCounterexampleAudit.md)
- [研究来源与缺口](notes/研究来源与缺口.txt)

## 真实素数谱与近根 Farey 弧

- [多重回返的全高度真素数预算](notes/多重回返的全高度真素数预算.md)
- [指定半高包的稀疏二进位移归约](notes/稀疏二进位移归约.md)

## 有理模型与宽弧

- [二进平移剔除弧上的真实素数谱预算](notes/二进平移剔除弧预算.md)
- [外层小分母弧和全分母主项](notes/小分母外层审计.md)
- [小分母宽弧和平方根分母薄弧](notes/无条件宽弧与近根薄弧.md)

## 差频窗口

- [真素数截断谱的差频窗口核查](notes/差频窗口核查.md)

## Fejér 内外壳

- [中央带逐点估计障碍](notes/中央带逐点估计障碍.txt)

## 真实滞后偏差

- [带符号素数对误差与短区间指数和](notes/实际偏差分析.md)

## 晚二进步长与权函数

- [实际二进切片误差的偶格换位](notes/偶格点的局部中心化.md)
- [晚二进步长与实际格点带权误差](notes/晚二进步长与带权误差审计.md)

## 跨分母的相关和

- [二进条件化和模十五轨道能量](notes/二进条件化和十五轨道能量.md)
- [半高包的已证指数与精确大偏差率](notes/半高包指数审计.md)
- [小分母外尾弧的无条件能量](notes/无条件小分母外尾弧.md)
- [跨剩余类行与相对四次矩的预算](notes/跨行预算.md)
- [静态长分母反演交叉审计](notes/静态长分母交叉审计.md)

## 有理格与导子

- [Pintz 主弧复核与深小弧分层](notes/Pintz复核与深小弧分层.md)
- [截断素数谱的高导子预算](notes/截断素数谱的高导子估计.md)
- [原始分子协方差的乘法导子分割](notes/原始分子协方差.md)
- [近根位移分离与薄层的真实能量](notes/近根位移与薄层.md)
- [连续余数簇的删除成本](notes/连续余数簇.md)
- [长分母静态高峰与短导子](notes/长分母静态高峰与短导子.md)
- [高导子双线性与原始字符尾](notes/高导子双线性与原始字符尾.md)

## 有理主模型与余项

- [Pintz 多项式主弧上的指定真二次能量](notes/Pintz多项式主弧真能量.md)
- [八阶指数配置的纯模型与真偏差审计](notes/八阶指数配置的纯模型与真偏差审计.md)
- [八阶真实偏差的中心化方差与数字删减](notes/八阶真实偏差的中心化方差与数字删减.md)
- [八阶位移的物理 Ramanujan 模型和真实残差方差](notes/八阶真实残差的物理模型与方差.md)
- [八阶真素数偏差中长进位的费用](notes/八阶真素数偏差的二进进位删减.md)
- [固定 Fourier 格点与素数对共振](notes/共振格点与局部窗口.md)
- [Ramanujan 主模型的分母尾项](notes/分母尾项.md)
- [半高点的真实素数多点估计](notes/半高多点与素数双差.md)
- [半高折叠与一次差分](notes/半高折叠与一次差分.md)
- [多项式守卫下的真实素数对余项](notes/多项式守卫与双线性余项.md)
- [大素因子分母的有号反演与共模对角项](notes/大素因子行的有号反演与共模对角.md)
- [大奇因子的既约分子密度](notes/奇因子对数阈值.md)
- [小奇因子标准弧的无条件真素数能量](notes/小奇因子标准弧真谱.md)
- [局部平均后可删的长位移等差数列](notes/局部平均后的等差位移删减.md)
- [晚二进包轨道与四项二幂差的真实均值](notes/晚二进包轨道与四项二幂差.md)
- [普通字符的 Gauss 因子、分母壳与真实半高峰](notes/普通字符短余因子核查.md)
- [正规差频的余类与平滑端带](notes/正规差频的余类与平滑端带.md)
- [正规长分母的主模型删减](notes/正规长分母的主模型删减.md)
- [深小弧混合角色的导子纤维删减](notes/深小弧混合角色的导子纤维删减.md)
- [物理 Ramanujan 截断与八阶剩余方差](notes/物理Ramanujan截断与八阶剩余方差.md)
- [高分母真谱转移与短阶预算](notes/真谱转移与短阶预算.md)
- [短位移平方误差隐含的素数总量估计](notes/短位移平方误差与实测素数质量.md)
- [短区间同余类方差可支付的二进回返](notes/短区间同余类方差与二进回返.md)
- [近平方根高导子协方差的尺度与可支付子类](notes/近根高导子筛和光滑分母.md)
- [长分母的余因子删减和局部字符配对](notes/长分母余因子与局部字符配对.md)
- [Dirichlet 次数取 n 后的长分母短剩余类](notes/长分母短剩余类.md)
- [静态长分母的有号 Farey 反演](notes/静态长分母反演.md)

## 短窗素数均方

- [深小弧的局部真谱与半高频率簇](notes/深小弧局部均方与半高簇.md)
- [实际短窗均方的文献量级](notes/短窗均方文献量级.md)
- [薄有理弧和二进回返删减后的粗窗覆盖](notes/粗弧覆盖障碍.md)

## 几何下界与方法的适用范围

- [几何下界与点态谱界的尺度](notes/公开验收与谱估计审计.md)
