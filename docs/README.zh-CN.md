# WPFormalization 形式化流程与 G2 验收结果

本仓库收录了论文 [《Uniform large-genus asymptotics of Weil–Petersson volumes and phase transitions of random hyperbolic surfaces》第六版（v6）](https://arxiv.org/abs/2610.35492v6) 中相关结果的 Lean 4 形式化证明。

**2026 年 12 月 24 日，G2 验收和独立解压复验均通过。** 验收依据的是[第六版发布前的送审稿](VERIFICATION.md)。689 项论文新结论全部核验通过，138 项证明义务全部解决。详见 [G2 回执](../audit/g2.json)和[构建、扫描及复验记录](../audit/evidence.json)。

## 从论文到 Lean

1. **建立目标和依赖关系。** [目标表](../audit/targets.json)将论文编号映射到 Lean 声明，[依赖图](../audit/dependency-graph.json)记录各结论之间的关系。[定理导航](RESULTS.md)可直达 26 条定理和 11 条推论的证明。
2. **阶段一证明带明确前提的结论。** 以定理 1.1 为例，[独立陈述](../Papers/WP/Challenge/Main.lean#L16)给出渐近展开、阶乘界与误差估计的量词，[参数化证明](../Papers/WP/Proof/Statements/V5/HigherOrder/GevreyOneStatements.lean#L213)列明对交数理论和几何模型的要求。
3. **阶段二构造对象并应用定理。** 逐项证明外部输入，验证各接口作用于同一套实际对象。[几何实现](../Papers/WP/Main.lean#L16)给出实际 WP 体积上的展开，[主定理](../Papers/WP/MainResult.lean#L12)代入 `jointTheory` 和 `jointGeometry`。[线性截断定理](../Papers/WP/MainResult.lean#L18)证明对每个充分小的固定正数 t，截断到 ⌊tg⌋ 后误差指数衰减，且对尖点数一致，指数衰减率可以依赖 t。
4. **构建并审查。** 编译指定的 Lean 目标，核对登记声明的公理依赖，检查 Verso 蓝图和依赖图。
5. **验收并独立复验。** 在可构建交付目录执行 G2，再把完整交付包解压到新目录，重复核验源码、登记、构建回执和站点。除工作目录外，两次记录一致。

## G2 验收结果

| 核验对象 | 结果 |
| --- | --- |
| [论文新结论](../audit/targets.json) | 689 / 689 项标记为 `VERIFIED` |
| [证明义务](../audit/obligations.json) | 138 / 138 项解决，其中包括 101 个外部输入 |
| [公理依赖](../audit/axioms.json) | 检查 1,830 条声明，未发现 `sorryAx` 或自定义公理 |
| [构建与源码扫描](../audit/evidence.json) | 1,062 个构建目标通过，扫描 46,872 份文件，未报告证明占位 |
| [蓝图与依赖](../audit/g2.json) | 1,016 个登记目标，3,753 条依赖边，图校验通过 |
| [G2 回执](../audit/g2.json) | 错误、警告、失败项均为零，三条复验队列为空 |

**验收边界**　在 1,016 个登记目标中，另外 327 项包括定义、已有文献结果和待核条目等，状态仍为 `INCOMPLETE`，未计入 689 项论文新结论。

HUANG 逐点估计适用于同一实际带边界几何族。固定亏格体积的余项采用逆平方根阶，亏格二排除了早先接口要求的逆一次阶，式 (U.4) 的首项等价保留。附录 V.4 采用作者 2026 年 12 月 1 日修订的端点计数。M.1 的一般曲面适用域和 N.1 的全时间热半群中间恒等式仍有范围限制。详见[原文对照与适用范围](VERIFICATION.md)。

## 本地核验

在仓库根目录用 Python 3.9 或更高版本运行以下命令，依次离线核对交付文件及登记记录、定位主定理、查找式 (U.4)。

```sh
python3 scripts/check_release.py
python3 scripts/lookup.py thm:intro-absolute
python3 scripts/lookup.py U.4
```

首次编译需要 elan、网络和足够的磁盘空间。工程锁定 Lean 4.34.1 和[依赖版本](../lake-manifest.json)。

```sh
lake exe cache get
lake build +Papers.WP.MainResult
```

编译整篇论文请运行 `lake build Papers.WP`。默认的 `lake build` 只编译公共库。要按验收清单重建全部 1,062 个目标，请运行 `python3 scripts/check_release.py --build`。

GitHub 提供证明源码、构建输入和验收记录。完整 G2 复验还需归档中的原版验收脚本、回执和生成站点。可在[英文首页](../README.md)查看如何用 Lean 打印主定理的公理依赖。
