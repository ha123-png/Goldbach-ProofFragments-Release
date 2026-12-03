# 筛行合批与逐行计算的等价性

筛分程序需要把 22 行不同权重的标志位路由到同一几何网格，并按目标桶计数。可以把若干行放在同一个宽整数的固定槽中，共用路由掩码和计数字段。要保证结果不变，路由掩码必须删除会跨行的目标位，计数步骤必须排除槽间进位。

Lean 的 **batchRoute_pack** 与 **batchFields_pack** 将合批输出逐槽还原成原逐行计算。证明要求槽宽为正、掩码位于槽内，以及每次加位满足 $\text{mask}+(\text{mask}\ll d)<2^{\mathrm{stride}}$。**collectBatch_eq** 与 **groupedBatchRows_eq** 处理最后一批行数不足时的零填充。[合批定义](lean/GlobalResidualBatchedRows.lean) · [槽等价证明](lean/GlobalResidualBatchedRowsSound.lean) · [尾批与汇总](lean/GlobalResidualBatchedRowsCollect.lean)

在真实物理块 75,000 上，Lean 检查合批后的 22 行逐字等于逐行结果，摘要为 388472354。该项内核计算约 3.98 秒，整文件为 12.217 秒。它使用物理筛页和几何路由的原定义，公开源码保存检查入口，运行需补齐 **GlobalFastGeometry** 等源码依赖。[真实块等式](lean/GlobalResidualBatchedRowsKernel.lean) · [退出码与测量](核验摘要.json)

另在同一真实块 75,449 上，每种路径轮换测量 12 次，重复读取同一准备结果。这样可以把初始准备时间与算术路径区别开。

| 单批行数 | 原生中位数 |
| --- | ---: |
| 逐行 | 1.164 ms |
| 2 | 1.778 ms |
| 4 | 2.948 ms |
| 8 | 5.355 ms |
| 11 | 7.556 ms |
| 22 | 14.791 ms |

在这个例子中，共用掩码减少了操作重复，却提高了算术运行时间。Lean 等式说明了这些路径的输出等价。耗时只适用于记录中的输入和运行方式。
