# 单位正方形装填的几何证书

边长 4.661 的方形容器能否装入 17 块单位方砖，使其内部两两不交，而且至少一块中心到左墙的距离不超过 1、轴向投影宽度超过 1.09？方砖的一条边平行于单位向量 (a,b) 时，它在横轴和纵轴上的投影宽度都为 |a|+|b|。下列证书分别约束一般布局、固定一块靠墙砖后的候选位置，以及在一处连续参数范围内移动的靠墙砖。覆盖所有连续姿态的排除结论仍待证明。

## 必定避开网点的方砖与通用计数

- `packing_has_grid_avoider` 证明，若容器内有十七块内部两两不交的方砖，必有一块的严格内部避开由 `{2997,5660,8323,10986}/3000` 在两轴生成的十六个点。`avoids_grid_width_gt` 与 `grid_avoider_axis_separation` 给出这块砖的宽度 `|a|+|b| > 9/8`，且其横纵中心坐标到相应四条网线的距离都大于 `0.23`。若这块砖自身距左墙至多 1，它的中心横坐标小于 `0.769`。实编通过，13.53 秒。[源码](十六固定网点/FixedSixteenGrid.lean) · [Lean 核验记录](十六固定网点/核验回执.txt)
- `card_mul_le_total_weight` 证明有限探针加权计数界。若每个探针最多位于一砖的严格内部，每砖权重至少为 `D`，则 `砖数 × D ≤ 总权重`。`inside_of_perturbation` 用两条投影的严格余量，给出中心与方向分量同时扰动时的入内判据。实编通过，9.69 秒。[源码](联合冲突/SquareProbeBudget.lean) · [Lean 核验记录](联合冲突/SquareProbeBudget.核验回执.md)
- `overlap_8_11` 对 17 姿态算例中零起算的第 8、11 行，证明两块砖的中心坐标和有理半角参数分别在闭半宽 `0.024382` 内扰动时，仍共享一个严格内部点。一般的 `stays_inside_box` 搬运投影余量。实编通过，11.32 秒。[源码](稳健重叠/OverlapBox.lean) · [Lean 核验记录](稳健重叠/核验回执.txt)

三份文件均可在采用 Lean 4.36.0 和固定 Mathlib 的项目中复核。先按照 [Lean 复现说明](../../../研究札记/窗口引理的Lean复现.md#lean-复现)配置环境，再以 `lake env lean -R <文件所在目录> <文件路径>` 检查各文件。所附本地公理检查仅列 `propext`、`Classical.choice` 和 `Quot.sound`。

## 固定一块靠墙砖后的最大兼容集

本节固定中心为 (0.546,0.546)、单位方向为 (220/221,21/221) 的靠墙方砖，其余称为附加砖。下文的「收费」指给每个测试点赋非负权重，然后对落在一块方砖严格内部的点求权重和。内部两两不交时，每个点的权重至多计入一块方砖。每块砖若取得至少 D，砖数乘 D 就不能超过所有点的总权重。

| 结果 | 适用范围与证据 |
| --- | --- |
| 附加砖最优值恰为 13 | 选取范围是与墙锚内部不交的 374 个固定候选姿态。两种整数分离轴计算重建 22,639 条冲突边。13 个互冲团给出上界，13 个兼容候选给出下界。[冲突证书](联合冲突/conflict_certificate.json) |
| 连续小邻域内至多 13 块附加砖 | 对 374 个姿态的中心坐标及单位方向分量，各取闭半宽 `174322459/10¹²`。在每个团内，5,819 个异盒对与 374 个同盒对的四轴重叠余量均为正。这个上界仅覆盖这些邻域的并集。[证书](稳健重叠/continuous_cliques.json) |
| 连续较宽邻域内至多 15 块附加砖 | 把上述四个坐标的闭半宽取为 `0.02`。170 个探针总权重 `15,224,044`，每个邻域内的方砖至少取得 `1,000,003`。另一个合法单砖姿态的内部测试点权重和仅为 `543,925`，可检验邻域覆盖的范围。[探针证书](加权探针/weighted_probes.json) |
| 避开网点的方砖取得的最小权重为 315,614 | 一块附加砖须在容器内、与锚内部不交，并且严格内部避开十六个网点。25 个中心盒乘两个半角区间覆盖相关姿态，4,704 个叶盒由精确区间运算核对，另有一个有理姿态达到最小值。若其余 15 块都落在较宽的邻域并集内，留给避开网点的方砖的权重至多 `223,999`。所以至少还有一块附加砖落在并集外。[最小值证书](联合冲突/grid_avoider_exact_minimum.json) · [核验器](联合冲突/grid_avoider_charge.py) |

另一组 17 姿态的内切圆条件虽成立，真实方砖仍有 24 对内部重叠，其中八对可取互不共用姿态的重叠见证，公共半角盒半宽 `0.001671`。用 170 个探针对这些固定域的计数仍留下真实多砖相交与连续覆盖问题。[重叠数表](稳健重叠/overlap_boxes.json) · [仅用探针的联合障碍](../combined_probe_obstruction.json)

### 哪些中心区域彼此等价？

十六个网点把漏点砖中心的每条坐标限制在五段之一，两轴合起来是 25 个矩形。按每一轴距中段的段数编号，取值为 0、1、2。把容器和所有方砖一起反射或旋转，两个轴可以交换、两端可以互换，因此只剩六类，由无序对 $(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)$ 标记。若题面固定左墙上一块指定姿态的方砖，使用这个归类时须同时变换墙和那块方砖，否则候选姿态的分离条件会改变。[中心限制的 Lean 证明](十六固定网点/FixedSixteenGrid.lean)

## 另一处靠墙砖的连续区间与规则重赋权

- 考察中心 `(1,7/10)`、半角 `1/3` 附近的靠墙姿态，证书给出完全合法的子盒及公共内核。以有理区间核得严格投影余量 `7888296282823/15223570894253500`，合法子盒体积 `18/1953125`。点组规则已有总权重 `16,940,160`，在这个参数范围内可封锁 `999,927` 的权重。每条规则含若干点组，若方砖的严格内部包含任一整组，该砖就取得规则的权重。若每组的凸包都与靠墙砖的严格内部相交，与靠墙砖分离的其他方砖就无法取得该规则的权重。其余 16 砖各满足原规则保证最低权重的条件、能取得至少 `996,481` 时，封锁权重超出所需阈值 `996,464` 达 `3,463`。原谓词允许宽度至多 `1.09` 或中心到每一面墙的距离都严格大于 1。多个高倾角墙锚仍需联合估计。[证书与确切盒端点](连续锚点/continuous_anchor_certificate.json)
- 对原 381 个收费规则轨道，用 30,823 个有理姿态做权重重分配试验。原权重在所附墙边见证上只收 `671,707`，低于比较阈值 `996,481`。独立保存的 87 个精确对偶见证总质量 `17437572108/10⁹`，高于 17，并核对每一原轨道的最大载荷。这在所用样本上给出原规则重赋非负权重的预算障碍，其他收费规则仍可另行研究。[对偶见证](连续锚点/靠墙探针权重-有理核对.json) · [核验脚本](连续锚点/near_wall_fee_test.py)
- 三个固定墙边姿态的附属复算中，封锁权重依次为 `1,020,618`、`776,405` 和 `910,348`，第二和第三项低于阈值 `996,464`。同一文件保留 R071 的固定姿态数表，其所用的最低权重只是针对该证书的比较值，应用于 `4.661` 时仍需新的统一证明。[样本和适用前提](anchor_charge_cases.json) · [脚本](verify_anchor_charges.py)

## 精确复算

从归档库根目录运行。姿态输入由装填专题保存，证书会核对原始字节的 SHA-256。[374 姿态输入](../wall_rule_obstruction.json) · [17 姿态输入](../incircle_obstruction.json)

```powershell
$packing = '方格与正方形装填/单位正方形装填/网点与靠墙约束'
$inputs = '方格与正方形装填/单位正方形装填'
python -B "$packing/联合冲突/packing_conflicts.py" --source "$inputs" --verify "$packing/联合冲突/conflict_certificate.json"
python -B "$packing/联合冲突/grid_avoider_charge.py" --verify "$packing/联合冲突/grid_avoider_exact_minimum.json"
python -B "$packing/加权探针/verify_weighted_probes.py" --poses "$inputs/wall_rule_obstruction.json"
python -B "$packing/加权探针/verify_uncovered_pose.py" --poses "$inputs/wall_rule_obstruction.json"
python -B "$packing/稳健重叠/verify_continuous_cliques.py" --poses "$inputs/wall_rule_obstruction.json"
python -B "$packing/稳健重叠/verify_overlap_boxes.py" "$inputs/incircle_obstruction.json"
```

上述六条命令的输入已随库提供。下面三条命令需要另行下载公开文件 `Taskcd246ba7422a3ce20e0bae50.lean` 的原始字节，保持行尾不变，SHA-256 为 `fc7780bebd059c8fae04c11744c7ae669e3feff749157324014fe566a69f9ea8`。将其本地路径赋给 `$publishedModule` 后运行下列命令。附录的 R071 样本还需单独下载数表中 source_url 指向的原始 JSON，再用 `--r071-file` 将文件传给脚本。复算只用 Python 标准库。[带收费规则的公开 Lean 源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a27f633f35d8f70d19ef83b91666410268d0b6d9/lean/Conjectures/Cuts/Taskcd246ba7422a3ce20e0bae50.lean)

```powershell
python -B "$packing/连续锚点/verify_continuous_anchor.py" --module "$publishedModule"
python -B "$packing/verify_anchor_charges.py" --module "$publishedModule"
python -B "$packing/连续锚点/near_wall_fee_test.py" --module "$publishedModule"
```
