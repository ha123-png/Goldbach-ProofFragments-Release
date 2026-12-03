# Fejér 模块的外部依赖

本库的 TeamFiniteFejerWindows 导入 GoldbachCircleToolkit.FejerSamplingKit。克隆本库后，还需从工具库检出下列固定提交，复编脚本会读取其 lean/GoldbachCircleToolkit 下的 FareySobolevKit.lean 与 FejerSamplingKit.lean。工具链为 Lean 4.36.0，Mathlib 固定为 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。[外部工具库固定基线](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/tree/db267b97d1f937a816df6f14ec4d6429448214df/lean)
