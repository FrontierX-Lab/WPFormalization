import Papers.WP.Proof.AlgebraicGeometry.ActualJointScalarIdentities
import Papers.WP.Proof.AlgebraicGeometry.ActualJointScalarBases
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMarked
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointProfileWindow
import Papers.WP.Proof.Analysis.ClosedKernelMoments
import Papers.WP.Proof.Statements
import Papers.WP.Proof.Analysis.UniformKernelRealMoments
import Papers.WP.Proof.Analysis.CriticalKernelLipschitz
import Papers.WP.Proof.Analysis.UniformKernelMoments
import Papers.WP.Proof.Intersection.CriticalHomogeneity
import Papers.WP.Proof.Intersection.ProfileMonotone
import Papers.WP.Proof.Marked.CriticalAnchor
import Papers.WP.Proof.Marked.CuspAll
import Papers.WP.Proof.Marked.CuspRefinement
import Papers.WP.Proof.Marked.DilatonMoments
import Papers.WP.Proof.Marked.FirstDegreeChildren
import Papers.WP.Proof.Marked.FirstDegreeLeading
import Papers.WP.Proof.Marked.FirstDegreeProof
import Papers.WP.Proof.Marked.GrowthBounds
import Papers.WP.Proof.Marked.IteratedRatios
import Papers.WP.Proof.Marked.LogGrowth
import Papers.WP.Proof.Marked.RatioBounds
import Papers.WP.Proof.Marked.SignedDilatonMoments
import Papers.WP.Proof.Marked.SingleMarkingProfile
import Papers.WP.Proof.Marked.SmallSeparating
import Papers.WP.Proof.Marked.VolumeRatios
import Papers.WP.Proof.Statements.AbsolutePrefactor
import Papers.WP.Proof.Statements.FirstDegree
import Papers.WP.Proof.Statements.Marked
import Papers.WP.Proof.Statements.MarkedCusp
import Papers.WP.Proof.Statements.MarkedExtensions
import Papers.WP.Proof.Statements.MarkedGenus
import Papers.WP.Proof.Statements.MarkedRatios
import Papers.WP.Proof.Statements.MarkedSeparating
import Papers.WP.Proof.Statements.QuadraticProfile
import Papers.WP.Proof.Statements.V5.Foundations.CoreStatements
import Papers.WP.Proof.Statements.V5.Foundations.ScalarComplements
import Papers.WP.Proof.Statements.Volumes
import Papers.WP.Proof.Volumes.BoundaryPolynomial
import Papers.WP.Proof.Volumes.GrowingBoundaryTheorem
import Verso
import VersoManual
import VersoBlueprint

/-! Generated v5 mathematical Blueprint chapter; see audit/v5/targets.json. -/

open Verso.Genre Verso.Genre.Manual Informal

set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.style.emptyLine false

#doc (Manual) "v5: Marked amplitudes and leading normalization" =>

# v5: Marked amplitudes and leading normalization

Source: paper v5. Informal statements and proof outlines below do not constitute checked Lean proofs.

:::definition "v5:eq:TL9" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.W, WP.profile") (uses := "v5:def:amplitude-state")
%%%
source := { document := "paper-v5", spans := #[{ page := "35", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL9", citation := "6.1 — Marked amplitude normalization", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 35, endLine := 41 } }] }
%%%

*6.1 — Marked amplitude normalization.*

Define Ubar, W=4^g Ubar(0) and the actual normalized degree profile c; Ubar is the same scriptU from (4.6).



$$`\overline U_{g,p}(\mathbf d)=a^h r^m U_{g,p}(\mathbf d),
 \qquad W_{g,p}=4^g\overline U_{g,p}(\mathbf0),
 \qquad c_{g,p}(\mathbf d)=
 \frac{\overline U_{g,p}(\mathbf d)}{\overline U_{g,p}(\mathbf0)}.`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Under the explicit numerical PsiTheory P, the specified finite intersection/amplitude model is used. Actual common DM/WP realization and identification remain separate and blocked; no realization follows from declaring P.
:::

:::proof "v5:eq:TL9" (uses := "v5:eq:H7")

The bar amplitude is exactly the same normalized amplitude; only the marking notation changes.

:::

:::proposition "v5:eq:TL10" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.uniform_kernel_moments, WP.uniform_kernel_real_moments") (uses := "v5:eq:P9")
%%%
source := { document := "paper-v5", spans := #[{ page := "35", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL10", citation := "6.2 — Closed-parameter kernel increment moments", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 48, endLine := 54 } }] }
%%%

*6.2 — Closed-parameter kernel increment moments.*

The moments are exactly those of (2.7), not a stronger new all-order estimate.



$$`1=\theta_0\le\theta_1\le\cdots,
   \qquad w_\ell:=\theta_\ell-\theta_{\ell-1}\ge0,
   \quad\theta_{-1}=0,
   \quad\sup_Y\sum_{\ell\ge0}(1+\ell)^k w_\ell<\infty.`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The increment at zero subtracts zero. Nonnegative weights and an integer majorant give the uniform bound for each fixed real order.
:::

:::proof "v5:eq:TL10" (uses := "v5:eq:P11")

Recall exactly the same nonnegative increments and fixed polynomial moments.

:::

:::proposition "v5:eq:TL11" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.W_uniform_log_growth, WP.W_uniform_exponential_factorial, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_W_uniform_log_growth, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_W_uniform_exponential_factorial") (uses := "v5:def:amplitude-state, v5:eq:P9, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "35", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL11", citation := "6.3 — Fixed-marking sublinear logarithmic asymptotic", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 57, endLine := 61 } }] }
%%%

*6.3 — Fixed-marking sublinear logarithmic asymptotic.*

For each fixed positive p, log W=logGamma(h)−h logA+o(g), uniformly in closed Y, with a coarse factorial bound for all stable genera.



$$`\log W_{g,p}=
   \log\Gamma(2g-2+p)-(2g-2+p)\log A(Y)+o(g),`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:eq:TL11" (uses := "v5:eq:H17, v5:eq:H21, v5:prop:harmonic")

The logarithmic model error is o(g) for each fixed positive p. At all degrees zero, m=3h/2−p/2 is a bounded central displacement. The model coefficient probability conversion leaves −h log A and a logarithmic h correction.

:::

:::proposition "v5:eq:TL12" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.dilatonCoeff, WP.shifted_dilaton, WP.dilaton_coefficient, WP.canonicalDilatonCoefficient, WP.canonical_shifted_dilaton_closed, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_shifted_dilaton, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_canonical_shifted_dilaton_closed, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_dilaton_hasSum, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_dilaton_coefficient_complex") (uses := "v5:def:amplitude-state, v5:eq:P9, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "35", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL12", citation := "6.4 — Shifted exact dilaton identity", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 71, endLine := 78 } }] }
%%%

*6.4 — Shifted exact dilaton identity.*

For stable states, including p=0,g≥2, h Ubar\_g,p(0)=Σ\_(d≥1)b\_d Ubar\_g,p+1(d,0^p); b\_d has the exact normalized Hbar coefficient.



$$`h\overline U_{g,p}(\mathbf0)=
 \sum_{d\ge1}b_d(Y)\overline U_{g,p+1}(d,0^p),
 \qquad
 b_d(Y)=\frac{X^{(d)}(Y)r^{d-1}}{a(2d+1)!!}
 =\frac13[z^{d-1}]\bar H_Y(z).`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:eq:TL12" (uses := "v5:eq:H6, v5:eq:TL9, v5:ext:dvv")

Apply ordinary dilaton to the actual external and background markings, moving background terms to the left. The true background weights are X derivatives with the exact a powers. The normalization contributes precisely r^(d−1)/a, including p=0,g≥2.

:::

:::proposition "v5:eq:TL13" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.canonicalDilatonCoefficient_hasSum, WP.canonicalDilatonCoefficient_moment_tsum_uniform, WP.dilaton_real_absolute_moments") (uses := "v5:eq:P9")
%%%
source := { document := "paper-v5", spans := #[{ page := "35", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL13", citation := "6.5 — Signed dilaton mass and absolute moments", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 82, endLine := 86 } }] }
%%%

*6.5 — Signed dilaton mass and absolute moments.*

The b\_d may have either sign; Σ b\_d=A and every fixed absolute polynomial moment is uniformly bounded.



$$`\sum_{d\ge1}b_d=A(Y),\qquad
 \sup_Y\sum_{d\ge1}(1+d)^k|b_d(Y)|<\infty`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* Absolute summability is proved for each fixed real order, uniformly through the endpoint.
:::

:::proof "v5:eq:TL13" (uses := "v5:claim:common-rescaled-analytic-disk, v5:eq:TL12")

Its exact coefficient formula b\_d=\[z^(d−1)\]Hbar/3 gives sum b\_d=A. Uniform compact analyticity of Hbar gives each fixed absolute polynomial moment; b\_d need not be positive.

:::

:::proposition "v5:eq:TL14" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.shifted_kdv_all_stable_genera, WP.V5.Task2.Foundations.joint_shifted_kdv_all_stable_genera") (uses := "v5:def:amplitude-state, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "35", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL14", citation := "6.6 — Shifted exact KdV identity", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 90, endLine := 97 } }] }
%%%

*6.6 — Shifted exact KdV identity.*

For p≥2 the degree-one amplitude equals a quarter handle term plus the ordered 3/2 separating sum, with no omitted a/r factor.



$$`\overline U_{g,p}(1,0^{p-1})
 =\frac14\overline U_{g-1,p+2}(\mathbf0)
 +\frac32\sum_{j=0}^g\sum_{s=0}^{p-2}\binom{p-2}s
 \overline U_{j,s+2}(\mathbf0)
 \overline U_{g-j,p-s}(\mathbf0).`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The shifted KdV formula includes the genus zero interpretation of the handle term and the full ordered genus and marking sum.
:::

:::proof "v5:eq:TL14" (uses := "v5:eq:TL9, v5:ext:kdv")

Differentiate the actual formal KdV identity p−2 times in the string variable. Weighted degree one multiplies by three; matching a,r powers yields exact 1/4 and 3/2 with no parameter factor.

:::

:::lemma_ "v5:lem:monotone" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.profile_monotone, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_profile_monotone") (uses := "v5:def:amplitude-state, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "35", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:monotone", citation := "6.1 — Monotonicity in the degrees", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 106, endLine := 116 } }] }
%%%

*6.1 — Monotonicity in the degrees.*

For every stable positive-marking state, the original amplitude decreases in any one degree and its normalized profile lies in \[0,1\].



For every stable $`(g,p)` with $`p\ge1`, every nonnegative degree tuple $`\mathbf d`, every $`1\le i\le p` and
every $`Y\in[0,y_0]`,

$$`\overline U_{g,p}(\mathbf d)\ge
 \overline U_{g,p}(\mathbf d+\mathbf e_i),
 \qquad 0\le c_{g,p}(\mathbf d)\le1.`

Amplitudes outside the dimension range are zero.

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:lem:monotone" (uses := "v5:eq:TL15")

This is the complete degree monotonicity and profile range assertion.

:::

:::proposition "v5:eq:TL15" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.normalized_set_raise_le, WP.normalized_profile_bounds, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_normalized_set_raise_le, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_normalized_profile_bounds") (uses := "v5:def:amplitude-state, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "35", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL15", citation := "6.7 — Degree monotonicity and zero convention", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 109, endLine := 114 } }] }
%%%

*6.7 — Degree monotonicity and zero convention.*

All stable positive-marking amplitudes decrease under any valid degree increment; normalized profiles lie in \[0,1\], including invalid-degree zeros.



$$`\overline U_{g,p}(\mathbf d)\ge
 \overline U_{g,p}(\mathbf d+\mathbf e_i),
 \qquad 0\le c_{g,p}(\mathbf d)\le1.`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:eq:TL15" (uses := "v5:claim:degree-adjacent-positive-difference")

The finite positive difference proves monotonicity at every coordinate by permutation symmetry; zero convention handles the dimension boundary.

:::

:::proposition "v5:claim:degree-adjacent-positive-difference" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.normalized_adjacent_degree_difference, WP.normalized_cons_raise_le, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_normalized_adjacent_degree_difference, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_normalized_cons_raise_le") (uses := "v5:def:amplitude-state, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "36", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Exact adjacent-degree positive difference", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 119, endLine := 141 } }] }
%%%

*Exact adjacent-degree positive difference.*

For h≥2, the exact difference of two adjacent barred amplitudes is the finite sum of kernel increments w\_l times the nonnegative kernel-free merging/contraction operator; bases and invalid degrees are treated separately.



We subtract the recursion at adjacent degrees. With
$`\mathbf d'=(d_2,\ldots,d_p)` fixed, let
$`\mathcal B_{\mathbf d'}(t)` denote the merging and contraction sums
in {bpref "v5:eq:H9"}[equation 4.8], with the kernel weight removed and $`d_1+\ell=t`.
These sums are nonnegative and vanish for
$`t>3g-3+p-|\mathbf d'|` by dimension. If
$`m=3g-3+p-|\mathbf d|\ge0`, shifting the kernel index gives

$$`\begin{aligned}
 \overline U_{g,p}(\mathbf d)
   &=\sum_{\ell=0}^m\theta_\ell
                      \mathcal B_{\mathbf d'}(d_1+\ell),\\
 \overline U_{g,p}(\mathbf d+\mathbf e_1)
   &=\sum_{\ell=1}^m\theta_{\ell-1}
                      \mathcal B_{\mathbf d'}(d_1+\ell).
 \end{aligned}`

Their difference is therefore
$`\sum_{\ell=0}^m w_\ell\mathcal B_{\mathbf d'}(d_1+\ell)\ge0`, which proves
{bpref "v5:eq:TL15"}[equation 6.7] for $`i=1`, and by symmetry for every $`i`. This includes
the dimension boundary by the zero convention. The difference identity is
used for $`h\ge2`; the finite bases satisfy the inequality directly because
$`\theta_1\ge\theta_0=1`.

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:claim:degree-adjacent-positive-difference" (uses := "v5:eq:H10, v5:eq:H9, v5:eq:TL10")

Shift the second pivot-kernel index in the exact finite recursion. The resulting theta\_l−theta\_l−1 coefficients are nonnegative. The h=1 bases satisfy the same inequality directly.

:::

:::proposition "v5:eq:TL16" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.W_cusp_uniform_bound, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_W_cusp_uniform_bound, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_cusp_bound_ratio") (uses := "v5:def:amplitude-state, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "36", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL16", citation := "6.8 — Uniform cusp-insertion upper ratio", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 144, endLine := 147 } }] }
%%%

*6.8 — Uniform cusp-insertion upper ratio.*

W\_g,p/W\_g,p+1≤C/(2g−2+p) in the stated stable cases, with C independent of p.



$$`\frac{W_{g,p}}{W_{g,p+1}}\le\frac C{2g-2+p}`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:eq:TL16" (uses := "v5:eq:TL12, v5:eq:TL13, v5:eq:TL15")

Divide the true shifted dilaton identity by the zero-degree child. The absolute b\_d sum is bounded independently of p. Every child profile is in \[0,1\], including degrees beyond dimension.

:::

:::proposition "v5:eq:TL17" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.constant_one_genus_exchange_all_stable, WP.V5.Task2.Foundations.joint_constant_one_genus_exchange_all_stable") (uses := "v5:def:amplitude-state, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "36", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL17", citation := "6.9 — Constant-one genus exchange", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 147, endLine := 150 } }] }
%%%

*6.9 — Constant-one genus exchange.*

For p≥2, W\_g−1,p+2≤W\_g,p; the 4^g normalization makes the constant exactly one.



$$`W_{g-1,p+2}\le W_{g,p},\qquad p\ge2.`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The constant one bound has the same stable range as the shifted identity and interprets the genus zero term as zero.
:::

:::proof "v5:eq:TL17" (uses := "v5:eq:TL14, v5:eq:TL15, v5:eq:TL9")

Drop positive separating terms in KdV. The parent degree-one amplitude is at most its degree-zero amplitude. The 4^g normalization converts 1/4 into exactly one.

:::

:::definition "v5:eq:TL18" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.separatingS, WP.separatingT") (uses := "v5:def:amplitude-state, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "36", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL18", citation := "6.10 — The two fixed-marking separating convolutions", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 164, endLine := 173 } }] }
%%%

*6.10 — The two fixed-marking separating convolutions.*

For fixed p≥2, define both S\_g,p and T\_g,p by the following formulas; all unstable factors vanish and all genus splits are ordered.

For fixed $`p\ge2`, define

$$`S_{g,p}=\frac1{W_{g,p}}
 \sum_{j=0}^g\sum_{s=0}^{p-1}\binom{p-1}s
 W_{j,s+1}W_{g-j,p-s},`



$$`T_{g,p}=\frac1{W_{g,p}}
 \sum_{j=0}^g\sum_{s=0}^{p-2}\binom{p-2}s
 W_{j,s+2}W_{g-j,p-s}.`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Under the explicit numerical PsiTheory P, the specified finite intersection/amplitude model is used. Actual common DM/WP realization and identification remain separate and blocked; no realization follows from declaring P.
:::

:::proof "v5:eq:TL18"

Introduce exactly the displayed mathematical object and stated conventions; subsequent theorems, rather than this definition, establish its estimates and identifications.

:::

:::proposition "v5:eq:TL19" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.separatingS, WP.separatingT, WP.separating_estimates, WP.separating_S_all_markings, WP.separating_T_two_markings, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_separating_estimates, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_separating_S_all_markings, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_separating_T_two_markings, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_separatingT_positive") (uses := "v5:def:amplitude-state, v5:eq:TL18, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "36", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL19", citation := "6.11 — Fixed-marking separating estimates", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 173, endLine := 176 } }] }
%%%

*6.11 — Fixed-marking separating estimates.*

For each fixed p≥2, S=O\_p(g^-2), T=O\_p(g^-1); the positive-genus T portion is O\_p(g^-2) and T\_g,2=O(g^-2).

For every fixed p≥2, uniformly in Y∈\[0,y0\], as g→∞. The positive-genus portion of T is O\_p(g^−2); T\_g,2=O(g^−2) because its genus-zero terms are unstable.

$$`S_{g,p}=O_p(g^{-2}),\qquad T_{g,p}=O_p(g^{-1}),`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:eq:TL19" (uses := "v5:claim:small-genus-splitting-sum, v5:eq:TL18, v5:eq:TL21")

Bounds bounded/small genera and records the separate genus-zero orders. The entropy has a strictly positive minimum on \[epsilon,1/2\], suppressing all macroscopic splits. These are the exact ordered S,T convolutions being estimated.

:::

:::proposition "v5:eq:TL20" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.W_small_genus_ratio_uniform, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_W_small_genus_ratio_uniform") (uses := "v5:def:amplitude-state, v5:eq:TL18, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "36", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL20", citation := "6.12 — Small-genus complementary ratio", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 183, endLine := 187 } }] }
%%%

*6.12 — Small-genus complementary ratio.*

For 1≤j≤epsilon g, the actual complementary W ratio is ≤(C\_p/g)^(2j+s), with the p−s=1 insertion order handled separately.



$$`\frac{W_{g-j,p-s}}{W_{g,p}}
 \le (C_p/g)^{2j+s}.`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:eq:TL20" (uses := "v5:eq:TL16, v5:eq:TL17")

Insert 2j+s cusps with O(1/g) cost at each step. Raise genus j times without loss; for final one marking insert 2j+1 cusps first so every comparison has parent p≥2.

:::

:::proposition "v5:claim:small-genus-splitting-sum" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.markedSplitSmallPositive_bound, WP.markedSplit_genus_zero_bound, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_markedSplitSmallPositive_bound, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_markedSplit_genus_zero_bound") (uses := "v5:def:amplitude-state, v5:eq:TL18, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "37", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Summing bounded and small genera", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 189, endLine := 201 } }] }
%%%

*Summing bounded and small genera.*

After the complementary ratio bound, the factorial majorant has geometric decay for j≤epsilon g; positive-genus separating sums are O\_p(g^-2), while the genus-zero stability thresholds give S=O\_p(g^-2) and T=O\_p(g^-1).



afterward insert $`s-1` cusps. This is possible because $`p\ge2`, and
the same exponent results. In the $`T` convolution both relevant
marking counts are already at least two.

The crude bound following {bpref "v5:eq:TL11"}[equation 6.3] makes the smaller-component
contribution a fixed polynomial in $`j` times

$$`(2j)!(C_p/g^2)^j g^{-s}.`

 Choose $`\varepsilon>0` small enough that successive factorial terms
have a ratio bounded by a fixed number below one. Their positive-genus
sum is $`O_p(g^{-2})`, also with any fixed polynomial in $`j`. For
genus zero, stability gives $`s\ge2` in $`S` and $`s\ge1` in $`T`;
direct use of {bpref "v5:eq:TL16"}[equation 6.8] gives the respective orders.

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:claim:small-genus-splitting-sum" (uses := "v5:eq:TL11, v5:eq:TL16, v5:eq:TL20")

The complementary component costs (C\_p/g)^(2j+s). Its coarse factorial bound controls the smaller component; choose epsilon so the factorial terms have ratio below one. The genus-zero stable thresholds s≥2 in S and s≥1 in T give their respective orders.

:::

:::proposition "v5:eq:TL21" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.macroscopic_split_entropy, WP.V5.Task2.Foundations.joint_macroscopic_split_entropy") (uses := "v5:def:amplitude-state, v5:eq:TL18, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "37", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL21", citation := "6.13 — Macroscopic splitting entropy", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 204, endLine := 208 } }] }
%%%

*6.13 — Macroscopic splitting entropy.*

For epsilon g≤j≤g/2 and fixed positive child marking counts, the logarithm of the actual ratio is ≤−2g H(j/g)+o(g), uniformly in Y.



$$`\log\frac{W_{j,s+c}W_{g-j,p-s}}{W_{g,p}}
 \le-2g\mathsf H(j/g)+o(g),\qquad c\in\{1,2\},`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The macroscopic split uses either seam count, all permitted labels and the closed parameter interval. Arbitrarily small linear losses give the uniform little-o estimate.
:::

:::proof "v5:eq:TL21" (uses := "v5:eq:TL11, v5:ext:stirling")

Use only positive fixed marking counts in the two children and parent, with uniform o(g) errors. Gamma/factorial logarithms yield −2g H(j/g), uniformly in the macroscopic splitting interval.

:::

:::proposition "v5:eq:TL22" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.fixed_marking_handle_ratio, WP.V5.Task2.Foundations.joint_fixed_marking_handle_ratio") (uses := "v5:def:amplitude-state, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "37", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL22", citation := "6.14 — Handle prefactor at p≥2", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 217, endLine := 221 } }] }
%%%

*6.14 — Handle prefactor at p≥2.*

The actual handle W ratio is O\_p(g^-1), by cusp insertion and constant-one genus exchange.



$$`\frac{W_{g-1,p+1}}{W_{g,p}}
 \le\frac Cg\frac{W_{g-1,p+2}}{W_{g,p}}=O_p(g^{-1})`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* For each fixed marking count at least two the intermediate ratio and its inverse genus bound are uniform on the closed parameter interval.
:::

:::proof "v5:eq:TL22" (uses := "v5:eq:TL16, v5:eq:TL17")

One additional cusp costs C/g. The remaining equal-complexity genus ratio is at most one when parent p≥2.

:::

:::proposition "v5:eq:TL23" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.quadratic_profile, WP.quadratic_profile_all_markings, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_quadratic_profile, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_quadratic_profile_all_markings") (uses := "v5:def:amplitude-state, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "37", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL23", citation := "6.15 — Quadratic profile error for at least two markings", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 241, endLine := 246 } }] }
%%%

*6.15 — Quadratic profile error for at least two markings.*

For fixed p≥2, 0≤1−c≤C\_p D(D+1)/g, with the invalid-degree convention explicitly retained.

For each fixed p≥2, all nonnegative tuples, uniformly over closed Y, and all sufficiently large stable genera. Dimension-invalid tuples are zero. The later one-marking extension is a distinct target.

$$`0\le1-c_{g,p}(\mathbf d)
 \le C_p\frac{|\mathbf d|(|\mathbf d|+1)}g,
 \qquad p\ge2.`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:eq:TL23" (uses := "v5:claim:degree-adjacent-positive-difference, v5:eq:TL10, v5:eq:TL15, v5:eq:TL16, v5:eq:TL19, v5:eq:TL22")

First prove only p≥2. Count at most d1+l+1 node pairs and sum the exact adjacent difference along a path from zero to the tuple. Retain invalid-degree zeros. The one-marking extension is a later separate target, so it is not a prerequisite for TL24 at p=1.

:::

:::proposition "v5:eq:TL24" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.marked_cusp, WP.marked_cusp_all, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_marked_cusp, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_marked_cusp_all") (uses := "v5:def:amplitude-state, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "37", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL24", citation := "6.16 — Two-sided cusp ratio for positive markings", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 250, endLine := 254 } }] }
%%%

*6.16 — Two-sided cusp ratio for positive markings.*

For each fixed p≥1, h W\_g,p/W\_g,p+1=A+O\_p(g^-1), uniformly in Y; the unmarked extension is a later subclaim.

For every fixed p≥1, uniformly over Y∈\[0,y0\], as g→∞. This node is only the positive-marking cusp ratio; the p=0 extension is separately proved.

$$`(2g-2+p)\frac{W_{g,p}}{W_{g,p+1}}
 =A(Y)+O_p(g^{-1}),\qquad p\ge1.`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:eq:TL24" (uses := "v5:eq:TL12, v5:eq:TL13, v5:eq:TL23")

The parent-p dilaton identity only uses a child profile with p+1 markings. Since p≥1 the needed child profile has at least two markings, avoiding one-marking circularity. Absolute polynomial b\_d moments sum the profile errors; A is uniformly positive.

:::

:::proposition "v5:claim:one-marking-profile-recovery" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.quadratic_profile_one_proof, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_quadratic_profile_one, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_one_marking_nonseparating, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_one_marking_separating, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_marked_cusp_zero") (uses := "v5:def:amplitude-state, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "37", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — One-marking quadratic profile recovery", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 257, endLine := 271 } }] }
%%%

*One-marking quadratic profile recovery.*

After the p≥1 cusp ratio is already proved, the p=1 handle/separating estimates permit the same adjacent-path argument and recover the quadratic profile bound.

For p=1, after the already proved p=1 cusp ratio, obtain 0≤1−c\_g,1(d)≤C d(d+1)/g uniformly on closed Y and all nonnegative degrees, including invalid-degree zeros.

To recover the one-marking profile without circularity, first use {bpref "v5:eq:TL16"}[equation 6.8]
twice, {bpref "v5:eq:TL17"}[equation 6.9] at parent marking count two, and the now two-sided ratio
{bpref "v5:eq:TL24"}[equation 6.16] at marking count one:

$$`\frac{W_{g-1,2}}{W_{g,1}}
 \le\frac C{g^2}\frac{W_{g-1,4}}{W_{g,2}}
 \frac{W_{g,2}}{W_{g,1}}=O(g^{-1}).`

 The separating terms at one marking have two positive genera.
Equation {bpref "v5:eq:TL16"}[equation 6.8], the inequality $`1/[j(g-j)]\le C/g`, and
$`T_{g,2}=O(g^{-2})` give

$$`\frac1{W_{g,1}}\sum_{j=1}^{g-1}W_{j,1}W_{g-j,1}
 \le\frac Cg\frac{W_{g,2}}{W_{g,1}}T_{g,2}=O(g^{-2}).`

 The same degree-difference argument now proves {bpref "v5:eq:TL23"}[equation 6.15] for $`p=1`.
Thus {bpref "v5:eq:TL24"}[equation 6.16] holds also for $`p=0`.

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:claim:one-marking-profile-recovery" (uses := "v5:claim:degree-adjacent-positive-difference, v5:eq:TL10, v5:eq:TL25, v5:eq:TL26")

Repeat the same exact difference argument without a merger term. Now the p=1 handle prefactor is independently O(1/g). The p=1 separating contribution is independently O(1/g²). The same fixed kernel moments sum the adjacent errors.

:::

:::proposition "v5:eq:TL25" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.one_marking_handle_recovery, WP.V5.Task2.Foundations.joint_one_marking_handle_recovery") (uses := "v5:def:amplitude-state, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "37", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL25", citation := "6.17 — One-marking handle ratio recovery", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 259, endLine := 264 } }] }
%%%

*6.17 — One-marking handle ratio recovery.*

Use the already proved positive-marking cusp ratio and parent-p=2 exchange to obtain W\_g−1,2/W\_g,1=O(g^-1).



$$`\frac{W_{g-1,2}}{W_{g,1}}
 \le\frac C{g^2}\frac{W_{g-1,4}}{W_{g,2}}
 \frac{W_{g,2}}{W_{g,1}}=O(g^{-1}).`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The one-marking case retains both comparison ratios with the inverse square genus factor and gives the inverse genus bound.
:::

:::proof "v5:eq:TL25" (uses := "v5:eq:TL16, v5:eq:TL17, v5:eq:TL24")

Two cusp insertions give C/g² in the numerator. Use genus exchange specifically at parent marking count two. The already proved p=1 two-sided cusp ratio bounds W\_g,2/W\_g,1 by O(g).

:::

:::proposition "v5:eq:TL26" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.separatingS_one_T_uniform, WP.separatingS_one_quadratic_uniform, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_separatingS_one_T_uniform, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_separatingS_one_quadratic_uniform, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_one_marking_separating") (uses := "v5:def:amplitude-state, v5:eq:TL18, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "38", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL26", citation := "6.18 — One-marking separating recovery", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 266, endLine := 270 } }] }
%%%

*6.18 — One-marking separating recovery.*

The p=1 separating convolution is O(g^-2), using T\_g,2 and the already proved p=1 cusp ratio.



$$`\frac1{W_{g,1}}\sum_{j=1}^{g-1}W_{j,1}W_{g-j,1}
 \le\frac Cg\frac{W_{g,2}}{W_{g,1}}T_{g,2}=O(g^{-2}).`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:eq:TL26" (uses := "v5:eq:TL16, v5:eq:TL19, v5:eq:TL24")

Each one-marking factor is compared to its two-marking factor with 1/\[j(g−j)\]≤C/g. T\_g,2=O(g^−2) because its genus-zero terms are unstable. The p=1 two-sided cusp ratio bounds W\_g,2/W\_g,1.

:::

:::proposition "v5:claim:unmarked-cusp-ratio-leading" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.marked_cusp_zero_proof, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_marked_cusp_zero") (uses := "v5:def:amplitude-state, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "38", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Unmarked leading cusp ratio", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 270, endLine := 271 } }] }
%%%

*Unmarked leading cusp ratio.*

Once the one-marking profile is proved, the exact dilaton identity at p=0 gives the same leading cusp-ratio estimate for g≥2.

For p=0,g≥2 and h=2g−2, h W\_g,0/W\_g,1=A+O(1/g) uniformly on closed Y, only after the one-marking profile has been proved.

The same degree-difference argument now proves {bpref "v5:eq:TL23"}[equation 6.15] for $`p=1`.
Thus {bpref "v5:eq:TL24"}[equation 6.16] holds also for $`p=0`.

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:claim:unmarked-cusp-ratio-leading" (uses := "v5:claim:one-marking-profile-recovery, v5:eq:TL12, v5:eq:TL13")

Use the genuine p=0 dilaton identity for g≥2. Its child now has the already established one-marking profile bound. Sum the signed coefficients using absolute moments.

:::

:::proposition "v5:eq:TL27" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.marked_genus, WP.marked_genus_all, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_marked_genus, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_marked_genus_all") (uses := "v5:def:amplitude-state, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "38", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL27", citation := "6.19 — Leading genus ratio for at least two markings", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 273, endLine := 276 } }] }
%%%

*6.19 — Leading genus ratio for at least two markings.*

For every fixed p≥2, W\_g−1,p+2/W\_g,p=1+O\_p(g^-1); the p=0,1 extension is separate.

For every fixed p≥2, uniformly over closed Y, as g→∞. The p=0,1 extension is separately proved; it is not a premise of this estimate.

$$`\frac{W_{g-1,p+2}}{W_{g,p}}=1+O_p(g^{-1}),\qquad p\ge2.`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:eq:TL27" (uses := "v5:eq:TL14, v5:eq:TL19, v5:eq:TL23")

Solve the exact KdV identity for the equal-complexity genus ratio. Its separating T term is O\_p(1/g). For p≥2 the degree-one parent profile equals 1+O\_p(1/g).

:::

:::proposition "v5:claim:genus-ratio-zero-one-markings" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.marked_genus_all, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_marked_genus_all, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_marked_cusp_all") (uses := "v5:def:amplitude-state, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "38", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Low-marking leading genus ratios", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 276, endLine := 278 } }] }
%%%

*Low-marking leading genus ratios.*

Add two markings to numerator and denominator and cancel the exact complexity factors using the already proved cusp ratios; this extends the genus ratio to p=0,1.

For each p in \{0,1\}, W\_g−1,p+2/W\_g,p=1+O\_p(1/g), uniformly in closed Y, as g→∞.

For $`p=0,1`, add two markings in numerator and denominator and use
{bpref "v5:eq:TL24"}[equation 6.16]; the two cusp products have the same complexity factors and
cancel. Hence {bpref "v5:eq:TL27"}[equation 6.19] holds for every fixed $`p\ge0`.

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:claim:genus-ratio-zero-one-markings" (uses := "v5:claim:unmarked-cusp-ratio-leading, v5:eq:TL24, v5:eq:TL27")

Apply the already proved positive-marking genus ratio after adding two markings. The positive-marking cusp products have matching complexity factors. The same cancellation at p=0 uses the subsequently proved unmarked cusp ratio.

:::

:::proposition "v5:eq:TL30" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.marked_ratios, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_marked_ratios, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_marked_derivative, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_marked_density") (uses := "v5:def:amplitude-state, v5:def:cusp-euler-density, v5:eq:P9")
%%%
source := { document := "paper-v5", spans := #[{ page := "38", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL30", citation := "6.20 — Marked logarithmic cusp derivative", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 295, endLine := 299 } }] }
%%%

*6.20 — Marked logarithmic cusp derivative.*

For fixed p≥1, x(log Φ\_g^(p))′=h Psi(x)+O\_p(Psi(x)); x=0 is interpreted by continuity.



$$`x\frac{(\Phi_g^{(p)})'(x)}{\Phi_g^{(p)}(x)}
 =h\Psi(x)+O_p(\Psi(x)),\qquad h=2g-2+p,`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The common geometric realization supplies the two marked ratios, the derivative and the density with their original normalizations.
:::

:::proof "v5:eq:TL30" (uses := "v5:eq:H8, v5:eq:TL24, v5:eq:TL9")

Identify the actual shifted zero-degree amplitudes with Phi derivatives. Adding a marking raises both h and the deficit by one. Invert the positive-marking cusp ratio with relative O\_p(1/g).

:::

:::proposition "v5:eq:TL31" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.marked_ratios, WP.Psi_XR_eq_kernel_ratio, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_marked_ratios, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_marked_derivative, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_marked_density") (uses := "v5:def:amplitude-state, v5:def:cusp-euler-density, v5:eq:P9")
%%%
source := { document := "paper-v5", spans := #[{ page := "38", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL31", citation := "6.21 — Marked genus generating-function ratio", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 299, endLine := 305 } }] }
%%%

*6.21 — Marked genus generating-function ratio.*

The genus ratio is 4r(Y)(1+O\_p(g^-1)); Psi=x/(Aar). It also holds at p=0 as separately justified.



$$`\frac{\Phi_{g-1}^{(p+2)}(x)}{\Phi_g^{(p)}(x)}
 =4r(Y)(1+O_p(g^{-1})),
 \qquad
 \Psi(x)=\frac{x}{A(Y)a(Y)r(Y)}.`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The common geometric realization supplies the two marked ratios, the derivative and the density with their original normalizations.
:::

:::proof "v5:eq:TL31" (uses := "v5:claim:genus-ratio-zero-one-markings, v5:eq:H8, v5:eq:TL27, v5:eq:TL9")

Identify the actual generating functions. The genus replacement leaves h fixed and lowers the deficit by one, giving exactly 4r. Use the proved p≥2 genus ratio. Use the separate low-marking extension for p=0,1.

:::

:::proposition "v5:eq:TL32" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.action_density_identifications") (uses := "v5:eq:P9")
%%%
source := { document := "paper-v5", spans := #[{ page := "38", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL32", citation := "6.22 — Exact action/density identification", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 309, endLine := 314 } }] }
%%%

*6.22 — Exact action/density identification.*

The true substitution v=T−Δs² proves H\_Y(r)=3I/(2Δ^(3/2)), Aar=I/√Δ and Psi=lambda/2.



$$`H_Y(r)=\frac{3I(Y)}{2\Delta^{3/2}},\qquad
 A(Y)a(Y)r(Y)=\frac{I(Y)}{\sqrt\Delta},\qquad
 \Psi(x)=\lambda(Y)/2.`

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The three equalities use the same root and action, with the factor of two in the density and the three halves power in the first normalization.
:::

:::proof "v5:eq:TL32" (uses := "v5:eq:P1, v5:eq:P9, v5:eq:SP2")

The actual H integral after v=T−Delta s² equals 3I/(2Delta^(3/2)). Insert A=H(r)/(3a),r=2Delta. The definition lambda=2Xsqrt(Delta)/I identifies Psi=lambda/2 exactly.

:::

:::proposition "v5:prop:marked-ratios" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.marked_ratios, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_marked_ratios, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_marked_derivative, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_marked_density") (uses := "v5:def:amplitude-state, v5:def:cusp-euler-density, v5:eq:P9")
%%%
source := { document := "paper-v5", spans := #[{ page := "38", pdf := some { path := "source/paper-v5.pdf" }, anchor := "prop:marked-ratios", citation := "6.2 — Marked cusp and genus ratios", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 318, endLine := 323 } }] }
%%%

*6.2 — Marked cusp and genus ratios.*

Fixed p≥1 cusp and genus generating-function estimates are uniform on 0≤Y<y0; genus also has p=0, with actual Psi=lambda/2.



For every fixed $`p\ge1`, uniformly for $`0\le Y<y_0` and $`x=X(Y)`, the
cusp ratio of $`\Phi_g^{(p)}` satisfies {bpref "v5:eq:TL30"}[equation 6.20] and the genus ratio
satisfies {bpref "v5:eq:TL31"}[equation 6.21], with $`\Psi(x)=\lambda(Y)/2`. The genus ratio
holds also at $`p=0`.

*Parameters and scope.* g,p,h,D,m,Y,W,c,A,b\_d,theta\_l,w\_l; fixed p constants may depend on p.

*Formalization boundary.* The common geometric realization supplies the two marked ratios, the derivative and the density with their original normalizations.
:::

:::proof "v5:prop:marked-ratios" (uses := "v5:eq:TL30, v5:eq:TL31, v5:eq:TL32")

Supplies the positive-marking cusp estimate with its vanishing Psi factor. Supplies the genus estimate, including p=0. Identifies the scalar with the actual density coordinate.

:::

:::proposition "v5:eq:PF1" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Theta, WP.moment₁, WP.Z, WP.kernel_action_moments, WP.kernel_action_moments_closed")
%%%
source := { document := "paper-v5", spans := #[{ page := "39", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:PF1", citation := "7.1 — Kernel moments and action normalization", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 22, endLine := 27 } }] }
%%%

*7.1 — Kernel moments and action normalization.*

Define Theta and M1 by their moment/derivative formulas and scriptZ=Aar^(3/2)=√2 I.



$$`\Theta=\sum_{\ell\ge0}w_\ell=-\frac1{\bar K'(1)},\qquad
 M_1=\sum_{\ell\ge0}\ell w_\ell=\frac{\bar K''(1)}{2\bar K'(1)^2},\qquad
 \mathcal Z=Aar^{3/2}=\sqrt2 I.`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The kernel moment identities include the closed interval, the full complex second derivative and the uniform bounds.
:::

:::proof "v5:eq:PF1" (uses := "v5:claim:common-rescaled-analytic-disk, v5:eq:P11, v5:eq:TL32")

Theta and M1 are the convergent increment moments. Expand (1-z)/Kbar at z=1 to compute both moments exactly. Its exact action identity gives A a r^(3/2)=sqrt(2) I.

:::

:::proposition "v5:eq:PF2" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.harmonic_variance_moment_identity") (uses := "v5:eq:PF1")
%%%
source := { document := "paper-v5", spans := #[{ page := "39", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:PF2", citation := "7.2 — Variance and moment identity", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 32, endLine := 35 } }] }
%%%

*7.2 — Variance and moment identity.*

The harmonic law variance equals 15/4−Hbar″(1)/Hbar(1)=1/(2ATheta).



$$`v_Y=\frac{15}{4}-\frac{\bar H''(1)}{\bar H(1)}=\frac1{2A\Theta}.`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The second derivative identity and the reciprocal variance formula hold together on the closed interval.
:::

:::proof "v5:eq:PF2" (uses := "v5:eq:P12, v5:eq:P2, v5:eq:PF1")

Differentiate the actual PGF to compute its variance. At Kbar(1)=0, Hbar′(1)=−3Hbar(1)/2 and Kbar′ relates to Hbar″. Theta=−1/Kbar′(1) converts the derivative expression to 1/(2ATheta).

:::

:::definition "v5:eq:PF3" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.markedModel") (uses := "v5:eq:PF1")
%%%
source := { document := "paper-v5", spans := #[{ page := "39", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:PF3", citation := "7.3 — Leading marked model", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 40, endLine := 45 } }] }
%%%

*7.3 — Leading marked model.*

Define scriptJ with exact Gamma(h),4^-g,√(πh),scriptZ^-h,r^(p/2),√(ATheta).



$$`\mathcal J_{g,p}(Y)=
 \frac{\Gamma(h)4^{-g}}{\sqrt{\pi h}}
 \mathcal Z(Y)^{-h}r(Y)^{p/2}\sqrt{A(Y)\Theta(Y)}.`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:PF3"

Introduce exactly the displayed mathematical object and stated conventions; subsequent theorems, rather than this definition, establish its estimates and identifications.

:::

:::proposition "v5:prop:prefactor" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.absolute_prefactor, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_absolute_prefactor, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_marked_derivative") (uses := "v5:eq:PF1, v5:eq:PF3, v5:eq:PF4, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "39", pdf := some { path := "source/paper-v5.pdf" }, anchor := "prop:prefactor", citation := "7.1 — Absolute marked prefactor", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 46, endLine := 54 } }] }
%%%

*7.1 — Absolute marked prefactor.*

The multiplicative constant is 1/π, fixed by the independent leading endpoint input; the uniform relative error is log(g+1)/g, not O(1/g).



For each fixed $`p\ge1`, uniformly for $`0\le Y<y_0`,

$$`\Phi_g^{(p)}(X(Y))=
 \frac{\mathcal J_{g,p}(Y)}{\pi}
 \left(1+O_p\!\left(\frac{\log(g+1)}g\right)\right).`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:prop:prefactor" (uses := "v5:eq:PF4")

The transport and endpoint matching prove exactly the full uniform prefactor statement.

:::

:::proposition "v5:eq:PF4" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.absolute_prefactor, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_absolute_prefactor, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_marked_derivative") (uses := "v5:eq:PF1, v5:eq:PF3, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "39", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:PF4", citation := "7.4 — Uniform leading marked prefactor", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 48, endLine := 53 } }] }
%%%

*7.4 — Uniform leading marked prefactor.*

For each fixed p≥1, Φ\_g^(p)(X(Y))=scriptJ/π times 1+O\_p(log(g+1)/g), uniformly on the half-open physical interval.



$$`\Phi_g^{(p)}(X(Y))=
 \frac{\mathcal J_{g,p}(Y)}{\pi}
 \left(1+O_p\!\left(\frac{\log(g+1)}g\right)\right).`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:eq:PF4" (uses := "v5:claim:near-critical-prefactor-anchor, v5:eq:PF11, v5:eq:PF9, v5:eq:SP13")

Anchors the true ratio uniformly for delta≤h^−2. Integrate its derivative bound from Y to Y\*=y0−h^−2. The exact log Z derivative identifies the integrated error. Z(Y\*) is asymptotic to a nonzero constant times h^−5, giving O\_p(log h/h).

:::

:::lemma_ "v5:lem:first-degree" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.first_degree, WP.first_degree_all_degrees, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_first_degree, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_first_degree_all_degrees") (uses := "v5:eq:PF1, v5:eq:PF5, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "39", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:first-degree", citation := "7.2 — First degree correction", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 63, endLine := 76 } }] }
%%%

*7.2 — First degree correction.*

For each fixed p≥1 use exactly D≤h^(1/4), closed Y and the quartic-in-D order-h^-2 remainder; the q term counts positive entries.



For each fixed $`p\ge1`, uniformly for $`Y\in[0,y_0]` and for degree tuples
with $`D\le h^{1/4}`,

$$`\begin{aligned}
 c_{g,p}(\mathbf d)&=1-\frac{\delta_p(\mathbf d)}h
       +O_p\!\left(\frac{(D+1)^4}{h^2}\right),\\
 \delta_p(\mathbf d)&=A\left\{
 \Theta\bigl(D^2+(p-4)D\bigr)+2M_1D+
 \frac{q(q+5-2p)}2\right\}.
 \end{aligned}`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:lem:first-degree" (uses := "v5:eq:PF5")

This is the full uniform first degree correction, with the number q of positive entries retained.

:::

:::proposition "v5:eq:PF5" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.degreeCorrection, WP.first_degree, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_first_degree") (uses := "v5:eq:PF1, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "39", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:PF5", citation := "7.5 — First degree correction polynomial", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 66, endLine := 75 } }] }
%%%

*7.5 — First degree correction polynomial.*

For fixed p≥1 and D≤h^(1/4), c=1−delta\_p/h+O\_p((D+1)^4/h²), with the exact D,p,positive-entry-count polynomial.

For every fixed p≥1, uniformly for Y∈\[0,y0\] and nonnegative degree tuples with D≤h^(1/4), h=2g−2+p→∞; q counts positive entries.

$$`\begin{aligned}
 c_{g,p}(\mathbf d)&=1-\frac{\delta_p(\mathbf d)}h
       +O_p\!\left(\frac{(D+1)^4}{h^2}\right),\\
 \delta_p(\mathbf d)&=A\left\{
 \Theta\bigl(D^2+(p-4)D\bigr)+2M_1D+
 \frac{q(q+5-2p)}2\right\}.
 \end{aligned}`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:eq:PF5" (uses := "v5:eq:PF6")

The exceptional zero-to-positive increments contribute 3−p,4−p,…,q+2−p, yielding q(q+5−2p)/2. Summing the cubic adjacent remainder gives the displayed quartic remainder over D≤h^(1/4).

:::

:::proposition "v5:eq:PF6" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.first_degree_adjacent_small, WP.degreeCorrection_adjacent, WP.normalizedChildren_separating_bound, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_first_degree_adjacent_small, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_normalizedChildren_separating_bound, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_first_degree_adjacent_formula") (uses := "v5:eq:PF1, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "40", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:PF6", citation := "7.6 — Leading adjacent-degree difference", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 95, endLine := 98 } }] }
%%%

*7.6 — Leading adjacent-degree difference.*

The displayed indicator of t=0 records missing zero-zero mergers and truncated node pair counts.

The leading adjacent difference is this formula plus the source remainder O\_p((D+1)^3/h²), with separating error O\_p((D+1)/h²), in the same D≤h^(1/4) regime.

$$`\frac Ah\left\{\Theta(2D+p-3)+2M_1+(2-z)\mathbf1_{t=0}\right\}.`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:eq:PF6" (uses := "v5:claim:one-marking-profile-recovery, v5:eq:H9, v5:eq:TL10, v5:eq:TL19, v5:eq:TL23, v5:eq:TL24, v5:eq:TL26, v5:eq:TL27")

Subtract adjacent pivot recursions and count admissible mergers and (t+l−1)\_+ ordered node pairs. The merger prefactor is A/h+O\_p(h^−2). Together with cusp ratios, the genus factor gives nonseparating prefactor 2A/h+O\_p(h^−2). The one-marking child-profile bound is available before this correction computation. Child profiles differ from one by at most C\_p(D+l+1)²/h. The p≥2 separating difference is O\_p((D+1)/h²). Handles the separate p=1 separating difference. High fixed moments control degree sums and the finite-deficit tail.

:::

:::proposition "v5:claim:dilaton-first-correction-summability" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.dilaton_large_degree_first_correction_tail") (uses := "v5:eq:PF1, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "40", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Summability of the first profile correction", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 109, endLine := 113 } }] }
%%%

*Summability of the first profile correction.*

For d>h^(1/4), use actual 0≤c≤1 and sufficiently high fixed absolute b\_d moments (order 12 suffices), rather than a pointwise small-degree remainder outside its range.



For $`d>h^{1/4}` in the dilaton identity, we use $`0\le c\le1`, the
quadratic growth of $`\delta_p`, and sufficiently high uniform absolute
moments of $`b_d`; moments of order twelve already bound the
tail of $`1+d^2/h` by $`O_p(h^{-2})`. This justifies summing the expansion,
although it gives no useful pointwise remainder at large degree.

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The absolute tail beyond the fourth root includes the first correction. Its inverse square complexity bound is uniform in the kernel parameter for each fixed marking count.
:::

:::proof "v5:claim:dilaton-first-correction-summability" (uses := "v5:eq:PF5, v5:eq:TL13, v5:eq:TL15")

Uniform absolute b\_d moments of order twelve control d>h^(1/4). Only 0≤c≤1 is used on that tail, not the small-degree expansion. The explicit delta polynomial grows at most quadratically; its actual remainder is only used in its valid range.

:::

:::proposition "v5:claim:signed-dilaton-moments" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.canonicalDilatonCoefficient_hasSum, WP.canonicalDilatonCoefficient_first_hasSum, WP.canonicalDilatonCoefficient_second_hasSum, WP.canonicalDilatonCoefficient_moment_summable, WP.signed_dilaton_moments_closed") (uses := "v5:eq:PF1, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "40", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Exact first three signed dilaton moments", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 117, endLine := 121 } }] }
%%%

*Exact first three signed dilaton moments.*

The exact sums of b\_d,d b\_d,d²b\_d have the displayed A and Hbar″ expressions; these are signed sums.

For every Y in the closed parameter interval, the three sums are signed, absolutely convergent sums of the actual b\_d.

The three signed dilaton moments are exact:

$$`\sum b_d=A,\qquad \sum d b_d=-A/2,\qquad
 \sum d^2 b_d=\bar H''(1)/3-7A/2.`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The signed moment identities use the full complex second derivative of the original function.
:::

:::proof "v5:claim:signed-dilaton-moments" (uses := "v5:eq:P2, v5:eq:TL12")

The exact b\_d=\[z^(d−1)\]Hbar/3 formula gives moments by differentiation. The root equation evaluates Hbar′(1)=−3Hbar(1)/2.

:::

:::proposition "v5:eq:PF7" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.transportBeta, WP.refined_cusp_proof, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_refined_cusp") (uses := "v5:eq:PF1, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "40", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:PF7", citation := "7.7 — Second-order cusp ratio transport data", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 124, endLine := 129 } }] }
%%%

*7.7 — Second-order cusp ratio transport data.*

For fixed p≥0, hW\_g,p/W\_g,p+1=A(1−beta\_p/h+O\_p(h^-2)), with the exact beta\_p expression.

For every fixed p≥0, stable states (including p=0,g≥2), uniformly in closed Y, with h=2g−2+p→∞.

$$`h\frac{W_{g,p}}{W_{g,p+1}}
 =A\left(1-\frac{\beta_p}h+O_p(h^{-2})\right),\qquad
 \beta_p=A\left\{\frac{7-2p}{4}\Theta-M_1+2-p\right\}-\frac12.`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:eq:PF7" (uses := "v5:claim:dilaton-first-correction-summability, v5:claim:signed-dilaton-moments, v5:eq:PF5, v5:eq:TL12")

Insert the child profile into the exact shifted dilaton sum, including p=0. Use the first correction for (d,0^p), replacing h+1 by h only at O\_p(h^−2) cost. The large-degree tail is summably O\_p(h^−2). Evaluate the signed quadratic moment combination and beta\_p exactly.

:::

:::proposition "v5:eq:PF8" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.marked_log_transport_all_markings, WP.V5.Task2.Foundations.joint_marked_log_transport_all_markings") (uses := "v5:eq:PF1, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "40", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:PF8", citation := "7.8 — Logarithmic marked transport equation", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 132, endLine := 136 } }] }
%%%

*7.8 — Logarithmic marked transport equation.*

The derivative is (h+beta\_p+O\_p(h^-1))/(Ar); only exact identities will subsequently be differentiated.

For fixed p≥0 on 0≤Y<y0, h=2g−2+p; the uniform O\_p(h^−1) numerator remainder is integrated later and is never differentiated.

$$`\frac{\mathrm{d}}{\mathrm{d}Y}\log\Phi_g^{(p)}(X(Y))
 =\frac{h+\beta_p+O_p(h^{-1})}{A r}.`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The logarithmic derivative for each fixed number of markings has the transport correction and an inverse complexity error after multiplication by the two scale factors.
:::

:::proof "v5:eq:PF8" (uses := "v5:eq:H8, v5:eq:PF7, v5:eq:TL9")

Invert the positive scalar cusp expansion. The actual derivative hierarchy gives dY log Phi=a Phi^(p+1)/Phi^p. Undo a,r powers to obtain exactly the denominator Ar.

:::

:::proposition "v5:eq:PF9" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.root_action_derivatives") (uses := "v5:eq:PF1")
%%%
source := { document := "paper-v5", spans := #[{ page := "40", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:PF9", citation := "7.9 — Root and action derivatives", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 140, endLine := 144 } }] }
%%%

*7.9 — Root and action derivatives.*

The actual persistent root satisfies r′=−(Theta+2), and (log scriptZ)′=−1/(Ar).



$$`r'=-(\Theta+2),\qquad
 (\log\mathcal Z)'=-\frac1{Ar}.`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The root derivative and logarithmic derivative of the saddle normalization are both evaluated before the critical endpoint.
:::

:::proof "v5:eq:PF9" (uses := "v5:eq:P3, v5:eq:PF1, v5:eq:TL32")

Its underlying kernel PDE is differentiated at K\_Y(r)=0. Use the exact derivative definition of Theta and the action Z. Differentiating the actual action gives I′=−a sqrt(Delta), hence (log Z)′=−1/(Ar).

:::

:::proposition "v5:eq:PF10" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.kernel_moment_derivatives") (uses := "v5:eq:PF1")
%%%
source := { document := "paper-v5", spans := #[{ page := "40", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:PF10", citation := "7.10 — Exact kernel moment derivatives", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 148, endLine := 155 } }] }
%%%

*7.10 — Exact kernel moment derivatives.*

The logarithmic derivatives of Theta and A have the displayed exact a′/a and r-dependent expressions.



$$`\begin{aligned}
 (\log\Theta)'&=\frac{a'}a+
                  \frac{2\Theta+1-2M_1}{r},\\
 (\log A)'&=\frac{3\Theta/2+3-1/A}{r}-\frac{a'}a.
 \end{aligned}`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* Both kernel logarithmic derivatives are evaluated on the full half-open interval, retaining the first moment, kernel logarithmic derivative and root factors.
:::

:::proof "v5:eq:PF10" (uses := "v5:eq:P1, v5:eq:PF1, v5:eq:PF9")

Differentiate the exact K,H parameter PDEs, including the moving root. The root derivative r′=−(Theta+2) fixes the moving-root terms. The first two moment derivative formulas express all root derivatives through Theta and M1.

:::

:::proposition "v5:eq:PF11" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.prefactor_transport_cancellation, WP.V5.Task2.Foundations.joint_prefactor_transport_cancellation") (uses := "v5:eq:PF1, v5:eq:PF3, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "40", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:PF11", citation := "7.11 — Primitive cancellation and integrable transport error", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 159, endLine := 166 } }] }
%%%

*7.11 — Primitive cancellation and integrable transport error.*

The exact beta\_p/(Ar) primitive cancels the model derivative, leaving |d log(Φ/scriptJ)/dY|≤C\_p/(hAr).

For each fixed p, uniformly on 0≤Y<y0 and sufficiently large h, with C\_p independent of Y.

$$`\frac{\beta_p}{Ar}
 =\frac12(\log(A\Theta))'+\frac p2(\log r)',\qquad
 \left|\frac{\mathrm{d}}{\mathrm{d}Y}\log
 \frac{\Phi_g^{(p)}(X(Y))}{\mathcal J_{g,p}(Y)}\right|
 \le\frac{C_p}{h A r}.`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The transport identity cancels the leading logarithmic terms. For each fixed marking count the remainder has denominator equal to complexity times the action factor times the root.
:::

:::proof "v5:eq:PF11" (uses := "v5:eq:PF10, v5:eq:PF3, v5:eq:PF7, v5:eq:PF8, v5:eq:PF9")

The explicit beta\_p polynomial is the exact correction coefficient. Its logarithmic derivative identities give the primitive cancellation. The leading action derivative cancels the h/(Ar) transport term. After cancellation its undifferentiated O\_p(1/h) transport error yields the derivative bound. The model log derivative has exactly those canceled terms.

:::

:::proposition "v5:eq:PF12a" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.endpoint_pure_limit, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_endpoint_pure_limit, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_endpoint_twos") (uses := "v5:eq:H4")
%%%
source := { document := "paper-v5", spans := #[{ page := "41", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:PF12a", citation := "7.12 — Leading pure-psi endpoint normalization", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 174, endLine := 177 } }] }
%%%

*7.12 — Leading pure-psi endpoint normalization.*

For the single sequence C\_g(2^(3g−3)), the limit is 1/π with error O(g^-1); this uses only the leading IZ/PI/Stirling input.



$$`C_g(2^{3g-3})=\frac1\pi+O(g^{-1}).`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The registered estimate and its joint specialization use the same intersection numbers and endpoint amplitude. The closed window is checked with the continuous value at the critical parameter.

Background links: {bpref "v5:rev:lem:endpoint-gevrey"}[v5:rev:lem:endpoint-gevrey].
:::

:::proof "v5:eq:PF12a" (uses := "v5:claim:endpoint-leading-normalization")

Use IZ with phi\_g=−2^g u\_g,0, apply the independently known GIKM leading zero-instanton asymptotic, then evaluate the H4 normalization by fixed-order Stirling. The all-order endpoint-Gevrey theorem and the unknown WP prefactor are not prerequisites.

:::

:::proposition "v5:eq:PF12" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.endpoint_string, WP.endpoint_pure_limit, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_endpoint_string, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_endpoint_pure_limit") (uses := "v5:eq:H4")
%%%
source := { document := "paper-v5", spans := #[{ page := "41", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:PF12", citation := "7.13 — Exact zero-marking endpoint reduction", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 191, endLine := 197 } }] }
%%%

*7.13 — Exact zero-marking endpoint reduction.*

String then dilaton gives the displayed finite product times C\_g(2^(3g−3)); for fixed p it equals 1/π+O\_p(g^-1).

For each fixed nonnegative integer p, put m=3g−3+p; the finite product is exact and its asymptotic is as g→∞.

$$`C_g(0^p,2^m)=
 \prod_{i=0}^{p-1}
 \frac{5(m-i)}{3(2g-3+p+m-2i)}\ C_g(2^{3g-3})
 =\frac1\pi+O_p(g^{-1}).`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The registered estimate and its joint specialization use the same intersection numbers and endpoint amplitude. The closed window is checked with the continuous value at the critical parameter.
:::

:::proof "v5:eq:PF12" (uses := "v5:eq:PF12a, v5:eq:primitive-string, v5:ext:dvv")

Each zero string step selects one degree-two marking with exact normalized coefficient 5/\[3(2g−3+p+m)\]. Remove the resulting degree-one marking by normalized dilaton with coefficient one. The finite product equals 1+O\_p(1/g), transferring the single-sequence normalization.

:::

:::proposition "v5:eq:PF13" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.endpoint_ratio, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_endpoint_ratio") (uses := "v5:eq:H4, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "41", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:PF13", citation := "7.14 — Endpoint harmonic ratio equals normalized psi number", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 205, endLine := 209 } }] }
%%%

*7.14 — Endpoint harmonic ratio equals normalized psi number.*

At Y=y0, the exact same amplitude/model ratio equals C\_g(0^p,2^m).



$$`\frac{\overline U_{g,p}(0^p;y_0)}
      {\mathcal M_{g,p}(0^p;y_0)}=C_g(0^p,2^m).`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:eq:PF13" (uses := "v5:eq:H12, v5:eq:H24, v5:eq:H3, v5:eq:H4")

The theta=1 endpoint amplitude is exactly the tau2-background intersection. The actual endpoint kernel coefficients all equal one. The endpoint harmonic denominator is exactly 3^(h+m)Gamma(h+m)/(4^g5^m m!). Their exact quotient is the normalized pure-psi C\_g(0^p,2^m).

:::

:::proposition "v5:claim:near-critical-prefactor-anchor" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.marked_prefactor_critical_relative, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_marked_prefactor_critical_relative, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_prefactor_extension, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_prefactor_closed_window, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_marked_derivative") (uses := "v5:eq:PF1, v5:eq:PF3, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "41", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Uniform near-critical leading anchor", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 214, endLine := 259 } }] }
%%%

*Uniform near-critical leading anchor.*

For 0≤y0−Y≤h^-2 the actual marked-function/model ratio is 1/π+O\_p(h^-1), by endpoint psi normalization, positive polynomial bounds and the bounded-displacement local limit.

For each fixed p≥1 and 0≤y0−Y≤h^−2, Phi\_g^(p)(X(Y))/J\_g,p(Y)=1/pi+O\_p(1/h), with the normalized endpoint interpreted continuously.

We now show that the endpoint value persists on a short interval
$`0\le y_0-Y\le h^{-2}`. The reason is that the amplitudes are polynomials
with nonnegative coefficients in the kernel coefficients, and these are
within a factor $`1+O(y_0-Y)` of their endpoint value one.
Here $`\theta_\ell=[z^\ell]\bar K_Y(z)^{-1}` are the rescaled kernel coefficients. Put $`\delta=y_0-Y`. The normalized kernels are analytic in $`\delta`
near zero on a common disk of radius greater than one. To see the
removable parameter singularity, apply the implicit-function theorem
to $`K_{y_0-\delta}(\delta\rho)/\delta` at $`(\delta,\rho)=(0,3)`;
its $`\rho` derivative is nonzero. Division by the persistent root
$`1-z` then gives $`\bar K_Y(z)/(1-z)=1+O(\delta)` on a smaller common disk.
Together with coefficient positivity this proves

$$`1\le\theta_\ell(Y)\le1+C\delta\quad\hbox{for all }\ell\ge0.`

By the positive recursion, $`\overline U` is a polynomial with nonnegative
coefficients in the variables $`\theta_\ell`, homogeneous of degree $`h`. At complexity one the bases have degree one, with $`\theta_0=1`;
each recursion adds one factor, while child complexities sum to $`h-1`.
Thus

$$`1\le\frac{\overline U_{g,p}(0^p;Y)}
                {\overline U_{g,p}(0^p;y_0)}
 \le(1+C\delta)^h.`

Next, for every $`Y`, we compare $`\mathcal J_{g,p}` with the harmonic
model at all degrees zero. Here $`m=3g-3+p=3h/2-p/2`. Since
$`\mathcal Z=Aar^{3/2}`, the powers of $`r` in $`a^hr^m\mathcal J_{g,p}` cancel
exactly. On the other hand, {bpref "v5:eq:H12"}[equation 4.11] and {bpref "v5:eq:H21"}[equation 4.20] give
$`\mathcal M_{g,p}(0^p;Y)=3^h\Gamma(h)4^{-g}(3A)^{-h}\Pr(S_h=m)`, and the
central estimate {bpref "v5:eq:H18"}[equation 4.17] at displacement $`-p/2`, with variance
$`v_Y=1/(2A\Theta)` from {bpref "v5:eq:PF2"}[equation 7.2], gives
$`\Pr(S_h=m)=\sqrt{A\Theta/(\pi h)}\,(1+O_p(h^{-1}))`. Hence

$$`a^h r^m\mathcal J_{g,p}(Y)
 =\Gamma(h)4^{-g}A^{-h}\sqrt{\frac{A\Theta}{\pi h}}
 =\mathcal M_{g,p}(0^p;Y)(1+O_p(h^{-1})),`

where the first equality is exact.
Its ratio to its endpoint value is $`1+O_p(h\delta)` when
$`0\le\delta\le h^{-2}`, by analyticity and uniform positivity of
$`A,\Theta`. Hence {bpref "v5:eq:PF12"}[equation 7.13]--{bpref "v5:eq:PF16"}[equation 7.17] prove
$`\Phi_g^{(p)}(X(Y))/\mathcal J_{g,p}(Y)=1/\pi+O_p(h^{-1})`
throughout that interval.

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The registered estimate and its joint specialization use the same intersection numbers and endpoint amplitude. The closed window is checked with the continuous value at the critical parameter.
:::

:::proof "v5:claim:near-critical-prefactor-anchor" (uses := "v5:eq:PF12, v5:eq:PF13, v5:eq:PF15, v5:eq:PF16")

Fixes the endpoint pure-psi normalization at 1/pi+O\_p(1/h). Identifies that exact endpoint ratio with the amplitude/model quotient. For delta≤h^−2, positive homogeneity moves the actual amplitude by 1+O(1/h). The analytic harmonic-model normalization moves by 1+O\_p(h delta) and supplies the same model scale.

:::

:::proposition "v5:eq:PF14" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Analysis.theta_critical_lipschitz, WP.critical_theta_closed_window")
%%%
source := { document := "paper-v5", spans := #[{ page := "41", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:PF14", citation := "7.15 — Uniform endpoint kernel coefficient approach", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 225, endLine := 228 } }] }
%%%

*7.15 — Uniform endpoint kernel coefficient approach.*

For every ell≥0, 1≤theta\_ell(Y)≤1+C(y0−Y) near the endpoint, with a constant independent of ell.

There are C,delta0>0 such that for every 0≤delta=y0−Y≤delta0 and every integer ell≥0, the same bound holds independently of ell.

$$`1\le\theta_\ell(Y)\le1+C\delta\quad\hbox{for all }\ell\ge0.`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The uniform inverse-kernel bound covers every degree and the stated matching window.
:::

:::proof "v5:eq:PF14" (uses := "v5:eq:P1, v5:eq:P11, v5:eq:P5, v5:ext:analytic-implicit")

Divide K\_(y0−delta)(delta rho) by delta and solve at (0,3), whose rho derivative is nonzero. The analytic series makes this endpoint division removable on one common complex disk. Divide by the persistent simple root factor 1-z. Combine coefficient positivity with the uniform disk estimate to bound all theta\_l by 1+Cdelta.

:::

:::proposition "v5:claim:kernel-polynomial-homogeneity" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.amplitude_kernel_polynomial, WP.V5.Task2.Foundations.joint_amplitude_kernel_polynomial") (uses := "v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "41", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Positive homogeneous amplitude polynomial", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 229, endLine := 238 } }] }
%%%

*Positive homogeneous amplitude polynomial.*

At complexity h each normalized amplitude is a polynomial with nonnegative coefficients, homogeneous of degree h in the theta variables.



By the positive recursion, $`\overline U` is a polynomial with nonnegative
coefficients in the variables $`\theta_\ell`, homogeneous of degree $`h`. At complexity one the bases have degree one, with $`\theta_0=1`;
each recursion adds one factor, while child complexities sum to $`h-1`.
Thus

$$`1\le\frac{\overline U_{g,p}(0^p;Y)}
                {\overline U_{g,p}(0^p;y_0)}
 \le(1+C\delta)^h.`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The multivariate representation has nonnegative coefficients and homogeneous degree exactly the complexity. It specializes at every parameter including the critical endpoint. The neighborhood comparison is recorded separately at PF15.
:::

:::proof "v5:claim:kernel-polynomial-homogeneity" (uses := "v5:eq:H10, v5:eq:H9")

Every recursion term adds one theta factor while child complexities sum to h−1. Write the constant bases using theta0=1 so every complexity-one base has degree one.

:::

:::proposition "v5:eq:PF15" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.normalized_critical_neighborhood_comparison, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_normalized_critical_neighborhood_comparison, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_zero_critical_ratio") (uses := "v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "41", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:PF15", citation := "7.16 — Positive homogeneous endpoint comparison", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 233, endLine := 238 } }] }
%%%

*7.16 — Positive homogeneous endpoint comparison.*

The normalized amplitude is a homogeneous positive polynomial of degree h in theta; its ratio to its endpoint lies in \[1,(1+Cδ)^h\].

At fixed valid (g,p), the ratio bound holds for all 0≤delta≤delta0; every normalized amplitude polynomial has exact total degree h.

$$`1\le\frac{\overline U_{g,p}(0^p;Y)}
                {\overline U_{g,p}(0^p;y_0)}
 \le(1+C\delta)^h.`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The registered argument is retained. The additional application uses the canonical joint theory of geometric intersection numbers on the original parameter range.
:::

:::proof "v5:eq:PF15" (uses := "v5:claim:kernel-polynomial-homogeneity, v5:eq:PF14")

Positive homogeneity of exact degree h lets coefficientwise theta bounds become a multiplicative hth-power bound. The endpoint theta=1 and nearby theta≤1+Cdelta give the two sides.

:::

:::proposition "v5:eq:PF16" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.marked_harmonic_normalization") (uses := "v5:eq:PF1, v5:eq:PF3, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "41", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:PF16", citation := "7.17 — Harmonic/local-limit normalization of the marked model", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 248, endLine := 253 } }] }
%%%

*7.17 — Harmonic/local-limit normalization of the marked model.*

The first equality is exact; the second is relative 1+O\_p(h^-1), uniformly for fixed p and closed Y.

For each fixed p≥1 at all-zero degrees, m=3h/2−p/2. The first equality is exact on 0≤Y<y0, with continuous normalized endpoint limit; only the second equality has relative O\_p(1/h).

$$`a^h r^m\mathcal J_{g,p}(Y)
 =\Gamma(h)4^{-g}A^{-h}\sqrt{\frac{A\Theta}{\pi h}}
 =\mathcal M_{g,p}(0^p;Y)(1+O_p(h^{-1})),`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The scaled model equality is exact on the half-open interval. The relative estimate against the zero tuple has the inverse complexity rate uniformly including the critical endpoint.
:::

:::proof "v5:eq:PF16" (uses := "v5:eq:H12, v5:eq:H18, v5:eq:H21, v5:eq:PF2, v5:eq:PF3")

Its exact definition cancels the a,r powers at m=3h/2−p/2. The true harmonic model has precisely its defined Gamma and A\_m factors. Convert A\_m to the actual lattice probability. At displacement −p/2 the relative central error is O\_p(1/h). Its exact variance identifies the leading probability as sqrt(ATheta/(pi h)).

:::

:::proposition "v5:eq:PF17" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.one_cusp_wp_leading, WP.V5.Task2.Foundations.joint_one_cusp_wp_leading") (uses := "v5:eq:PF1, v5:eq:PF3, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "42", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:PF17", citation := "7.18 — One-cusp WP leading asymptotic", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 276, endLine := 280 } }] }
%%%

*7.18 — One-cusp WP leading asymptotic.*

At Y=0, the exact constants give the displayed V\_g,1 leading term with relative O(log(g+1)/g).



$$`V_{g,1}=\frac{\Gamma(2g-1)(4\pi^2)^{2g-2}}{\sqrt{\pi g}}
 \left(1+O\!\left(\frac{\log(g+1)}g\right)\right).`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The volume at one cusp uses the joint intersection theory and the gamma and square root normalization with logarithmic loss divided by genus.
:::

:::proof "v5:eq:PF17" (uses := "v5:eq:H8, v5:eq:PF3, v5:eq:PF4")

Set p=1,Y=0. Use exact r=pi²/2,A=1/pi²,Theta=2,Z=pi/(2sqrt2). The actual first cusp-series derivative at zero is V\_g,1/(2pi²)^(3g−2).

:::

:::proposition "v5:claim:boundary-probability-weights" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.boundaryVolumeModel_div_eq_profile_tsum, WP.V5.Task2.Foundations.boundary_probability_moments, WP.joint_boundaryVolumeModel_div_eq_profile_tsum") (uses := "v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "42", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Boundary length probability weights and moments", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 289, endLine := 304 } }] }
%%%

*Boundary length probability weights and moments.*

Normalize each sinh(x)/x series to a probability law. Its moments imply E\[d\_i(d\_i+1)\]≤x\_i²/2 and D(D+1)≤nΣd\_i(d\_i+1).



For completeness, we derive the boundary-length consequence stated in the
introduction. Fix $`n\ge1`, put $`x_i=L_i/2`, and set $`S(x)=\sinh(x)/x`,
with $`S(0)=1`. At $`Y=0`, the normalization {bpref "v5:eq:TL9"}[equation 6.1] gives
$`c_{g,n}(\mathbf d)=[\tau_{d_1}\cdots\tau_{d_n}]_{g,n}/V_{g,n}`.
Thus the volume polynomial, extended by zero outside its degree range, is

$$`\frac{V_{g,n}(\mathbf L)}{V_{g,n}}
 =\sum_{\mathbf d\ge0}c_{g,n}(\mathbf d)
   \prod_{i=1}^n\frac{x_i^{2d_i}}{(2d_i+1)!}.`

Divide by $`\prod_i S(x_i)` and regard the product weights as the law of
independent nonnegative integers $`d_i`. The identity
$`\sum_{d\ge0}(2d)(2d+1)x^{2d}/(2d+1)!=x^2S(x)` gives
$`\mathbb E[d_i(d_i+1)]\le x_i^2/2`. Since
$`D(D+1)\le n\sum_i d_i(d_i+1)`, where $`D=\sum_i d_i`,
{bpref "v5:eq:TL23"}[equation 6.15], including its one-marking case, yields

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The full profile expansion on the joint theory is paired with product probability normalization, the individual quadratic moment bound in boundary lengths and the total degree inequality.
:::

:::proof "v5:claim:boundary-probability-weights" (uses := "v5:def:wp-brackets, v5:eq:TL9")

Normalize each sinh(x)/x Taylor series to a probability law, including its point mass at x=0. Its exact factorial coefficient identity bounds E\[d(d+1)\] by x²/2, and Cauchy–Schwarz gives D(D+1)≤n sum d\_i(d\_i+1).

:::

:::proposition "v5:eq:boundary-factor" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.growing_boundary_factor, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_growing_boundary_factor, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_measured_boundary_factor")
%%%
source := { document := "paper-v5", spans := #[{ page := "42", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:boundary-factor", citation := "7.19 — All-length quantitative boundary factor", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 305, endLine := 309 } }] }
%%%

*7.19 — All-length quantitative boundary factor.*

For fixed n≥1 and every nonnegative length vector, the normalized volume/product-sinh ratio lies below one and has deficit ≤(C\_n/g)ΣL\_i²; the growing-length asymptotic follows for L\_i=o(√g).

For every fixed n≥1 there is C\_n independent of genus and every nonnegative boundary-length vector such that the displayed estimate holds (after absorbing bounded stable genera). The consequent asymptotic requires each L\_i=o(sqrt(g)).

$$`0\le 1-\frac{V_{g,n}(\mathbf L)}{V_{g,n}\prod_i S(L_i/2)}
 \le \frac{C_n}{g}\sum_{i=1}^n L_i^2.`

*Parameters and scope.* g,p,h,Y,D,q,Theta,M1,A,r,a,Z,J and b\_d as defined; source derivatives distinguish kernel argument from parameter.

*Formalization boundary.* The joint realization identifies the boundary factor for the measured cusp mass and the actual WP moduli measure, including the continuous value at zero lengths.
:::

:::proof "v5:eq:boundary-factor" (uses := "v5:claim:boundary-probability-weights, v5:claim:one-marking-profile-recovery, v5:eq:TL15, v5:eq:TL23")

The normalized boundary-volume ratio is the expectation of the exact degree profile. The p≥2 profile deficit is at most C\_n D(D+1)/g. Supplies the same bound for n=1. Gives the lower inequality and bounds dimension-invalid zero-extended terms.

:::
