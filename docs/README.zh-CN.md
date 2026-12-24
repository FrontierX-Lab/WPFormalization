# WPFormalization 中文导读

本分支整理了 [《Uniform large-genus asymptotics of Weil–Petersson volumes》](https://arxiv.org/abs/2610.35492v5) 第五版的 Lean 4 证明。主定理讨论亏格趋于无穷时 Weil–Petersson 体积的渐近展开，误差界对所有尖点数一致。

## 从主定理开始

1. [定理 1.1 的独立陈述](../Papers/WP/Challenge/Main.lean#L16) 写明展开、阶乘界和余项的量词。
2. [几何实现](../Papers/WP/Main.lean#L16) 给出实际体积和交数理论上的证明。
3. [主结果](../Papers/WP/MainResult.lean#L12) 把两者接起来。[线性截断](../Papers/WP/MainResult.lean#L18) 证明对任意充分小的正数 t，截断到 ⌊tg⌋ 时误差指数衰减。

[按论文编号浏览](RESULTS.md) 可以直达 26 条定理和 11 条推论的 Lean 声明。要查引理、公式或其他登记项，可在仓库根目录运行以下命令。同号公式和定理会分别列出。

```sh
python3 scripts/lookup.py 1.1
python3 scripts/lookup.py U.4
python3 scripts/lookup.py v5:thm:intro-absolute
```

## G2 验收范围

[验收记录](../audit/g2.json) 显示 G2 通过。689 项论文新结论全部标为 `VERIFIED`，138 项证明义务均已解决，其中包括 101 项外部输入。另有 327 个登记条目处于 `INCOMPLETE`，包括定义、已有结果和待核条目等。请按[版本差异与适用范围](VERIFICATION.md)阅读这些数字。

HUANG 的逐点估计使用同一实际带边界几何族。固定亏格的体积余项采用逆平方根阶，亏格二排除了早先接口要求的逆一次阶，式 (U.4) 的首项等价保留。附录 V.4 采用作者修订的端点计数。M.1 的一般曲面适用域和 N.1 的全时间热半群中间恒等式仍有范围限制。

## 本地核验

用 Python 3.9 或更高版本运行 `python3 scripts/check_release.py`，即可离线检查文件哈希、登记关系、公理记录和源码位置。首次编译需要 elan、网络和足够的磁盘空间。

```sh
lake exe cache get
lake build +Papers.WP.MainResult
```

编译整篇论文请运行 `lake build Papers.WP`。仅运行 `lake build` 会选中默认公共库。执行 `python3 scripts/check_release.py --build` 可按原清单编译 1,062 个目标。详见[构建说明](../README.md)和[核验范围](VERIFICATION.md)。
