# Source of the standard Wiener proof dependencies

The retained Lean files come from [the authors’ Brownian motion formalization](https://github.com/RemyDegenne/brownian-motion/tree/a7ad7af662044313bc80a7c0756360fb3745f931) and [their projective extension library](https://github.com/RemyDegenne/kolmogorov_extension4/tree/7d76e184c3d2138a2741baf923b57e9a01b9cf25). Their copyright notices and the Apache 2.0 license accompany the files. The mathematical account is in [A formalization of Brownian motion in Lean](https://arxiv.org/abs/2511.20118).

The retained subset supplies the projective extension, scalar Gaussian fourth moment and continuous modification used by `StandardWiener.lean`. Its canonical modules are under `Vendor.StandardWiener`, and the source imports still use the forwarding prefix `WPFormalization.Probability.StandardWiener.Upstream`. For Lean and Mathlib 4.34.1, the port removes an already available `Set.indicator_apply_apply`, adds the explicit Polish-space import, and adapts tactics and coercions in `Chaining.lean` and `KolmogorovChentsov.lean`.

`WP.Probability.Wiener.standardWienerPathLaw` is a probability measure on `C(ℝ≥0, ℝ)`. The theorem `coordinate_isBrownian_standardWienerPathLaw` identifies its evaluation process with the pinned `IsBrownianReal` predicate. The proof uses the pinned `BrownianReal.projectiveFamily`, so its finite-dimensional laws and variance normalization are those of that definition.

The original `thm:wp-brownian-plane` and `cor:wp-bp-volume` in `source/arxiv-v5/14o-brownian-plane.tex` use Brownian motion in the spine transfer. `ActualBrownianPlaneWiener.lean` supplies it from this probability law. The finite marked tree contour, original Brownian sphere reroot and CLG coupling hypotheses remain explicit, along with radial absolute continuity for the corollary. The spine transfer still uses the registered Whitt martingale functional limit theorem.

The original unshifted integer-depth label process in (Y.8) is also realized against this same law by `strict_spine_raw_fclt_with_Wiener_law`, for every strict initial angle and the common positive scale. Its sole registered admission is `classical_whitt_discrete`.
