# 数论与离散几何的窗口方法

| 问题 | 独立结果 |
| --- | --- |
| [二次素数](../素数相关与窗口/二次素数/README.md) | 将 n²+1 的指数和接到有限 Fejér 方差恒等式，并改写为 von Mangoldt 权重 |
| [孪生素数](../素数相关与窗口/固定素数间距/README.md) | 用窗宽二阶差分提取任意固定滞后的序列自相关 |
| [三点不共线](../方格与正方形装填/三点不共线/README.md) | 将共线三元组的端点权重改写为区间覆盖次数，并给出四格反例 |
| [正方形装填](../方格与正方形装填/单位正方形装填/README.md) | 三组有理姿态检验规则重赋权、内切圆条件和固定点计数的局限 |
| [Erdős #1210](../互素集合与调和和/互素窗口/README.md) | 将两两互素整数集的倒数和问题归约到窗口计数差的可求和上界 |
| [Erdős #288](../互素集合与调和和/两段调和和/README.md) | 证明两段倒数和为整数的分母约束，推导两段右端点的渐近分离 |

## Lean 复现

单独克隆本库即可取得证明文件与所附记录。重新检查 Lean 源码还需要 Lean 4.36.0、Mathlib 固定修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，以及另外两个仓库的固定版本。[Fejér 依赖](../素数相关与窗口/滑动窗口/DEPENDENCIES.md) · [二次素数依赖](../素数相关与窗口/二次素数/DEPENDENCIES.md)

下例从本库根目录开始，将另外两个仓库检出到临时目录，并在固定的 `goldbach-proofs/lean` 项目获取 Mathlib 缓存。已有按相同修订配置的 checkout 可直接替换这些路径。首次运行需能访问 GitHub 和 Lean 的构建缓存。

```powershell
$archive = (Get-Location).Path
$deps = Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid().ToString())
New-Item -ItemType Directory -Path $deps | Out-Null
$toolkit = Join-Path $deps 'goldbach-grh-circle-toolkit'
$goldbach = Join-Path $deps 'goldbach-proofs'
git clone --no-checkout https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit.git $toolkit
git -C $toolkit checkout --detach db267b97d1f937a816df6f14ec4d6429448214df
git clone --no-checkout https://github.com/CGandGameEngineLearner/goldbach-proofs.git $goldbach
git -C $goldbach checkout --detach 0660e15f8fbbf81cf88c01a4e8af17d6437e1382
Set-Location -LiteralPath (Join-Path $goldbach 'lean')
lake exe cache get
lake env python -B (Join-Path $archive '素数相关与窗口/滑动窗口/replay_lean.py') --toolkit-lean (Join-Path $toolkit 'lean') --goldbach-lean (Get-Location).Path --out (Join-Path $deps 'olean') --applications
```

脚本按导入顺序写入指定位置的 `.olean` 文件。省略 `--applications` 和 `--goldbach-lean` 时，只检查 Fejér 模块及其两个 Lean 用例。如果外部仓库的普通克隆没有取到指定提交，需另行获取依赖页列出的确切源码版本；对所附历史日志的核查无需重编。
