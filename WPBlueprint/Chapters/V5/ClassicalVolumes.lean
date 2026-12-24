import Papers.WP.Proof.Statements
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Papers.WP.Proof.Analysis.PainleveNativeDecay
import Papers.WP.Proof.Analysis.PainleveNativeJumpBridge
import Papers.WP.Proof.External.IntersectionEstimates
import Papers.WP.Proof.External.KdV
import Papers.WP.Proof.External.Painleve
import Papers.WP.Proof.External.PainleveAnalyticData
import Papers.WP.Proof.External.PainleveAnalyticDefinitions
import Papers.WP.Proof.External.PainleveDefinitions
import Papers.WP.Proof.External.PainleveGIKM
import Papers.WP.Proof.External.SpecialFunctions
import Papers.WP.Proof.HigherOrder.EndpointFormal
import Papers.WP.Proof.HigherOrder.PainleveFormalRecurrences
import Papers.WP.Proof.HigherOrder.V5SlitComparisonDefinitions
import Papers.WP.Proof.Intersection.PrimitivePointBounds
import Math.Probability.BoundedOptionalStopping
import Papers.WP.Proof.Statements.BracketDifferences
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.CoefficientComponents
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.CoefficientDefinitions
import Papers.WP.Proof.Statements.V5.Foundations.GenericClassics
import Papers.WP.Proof.Statements.V5.Foundations.StringAndKdV
import Papers.WP.Proof.Statements.V5.HigherOrder.ClassicalStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.EndpointStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Repr.ComplexDilatonStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Repr.MGFContinuityStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Repr2.ContourSubstitutionStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Repr2.FixedCuspFirstCoefficientStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Repr2.SlitComparisonStatements
import Verso
import VersoManual
import VersoBlueprint

/-! Generated v5 mathematical Blueprint chapter; see audit/v5/targets.json. -/

open Verso.Genre Verso.Genre.Manual Informal

set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.style.emptyLine false

#doc (Manual) "v5: Classical inputs: intersections and analysis" =>

# v5: Classical inputs: intersections and analysis

Source: paper v5. Informal statements and proof outlines below do not constitute checked Lean proofs.

:::proposition "v5:ext:beta-integral" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.beta_integral_real")
%%%
source := { document := "paper-v5", spans := #[{ page := "19", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Euler beta integral for kernel coefficients", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 39, endLine := 48 } }] }
%%%

*Euler beta integral for kernel coefficients.*

For positive real parameters $`\alpha,\beta`,

$$`\int_0^1t^{\alpha-1}(1-t)^{\beta-1}\,dt=\frac{\Gamma(\alpha)\Gamma(\beta)}{\Gamma(\alpha+\beta)}.`

 Its half-integer specializations give the kernel double-factorial coefficients.

*Parameters and scope.* Positive alpha,beta; integrable endpoint powers and valid termwise integration for the entire factorial series.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.

*Literature.* Mathlib Analysis/SpecialFunctions/Gamma/Beta.lean provides beta integral and beta/Gamma relation; exact specialization and termwise integration need proof.
:::

:::proof "v5:ext:beta-integral"

Independent external theorem; use only the stated scope and exact literature/library evidence. This report does not prove its actual existence or application. Mathlib Analysis/SpecialFunctions/Gamma/Beta.lean provides beta integral and beta/Gamma relation; exact specialization and termwise integration need proof.

:::

:::proposition "v5:ext:pringsheim" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.pringsheim_nonnegative")
%%%
source := { document := "paper-v5", spans := #[{ page := "20", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Pringsheim positive-coefficient singularity theorem", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 103, endLine := 112 } }, { citation := "Source convention or proof step — Pringsheim positive-coefficient singularity theorem", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 128, endLine := 137 } }] }
%%%

*Pringsheim positive-coefficient singularity theorem.*

A power series with nonnegative real coefficients and finite positive convergence radius R cannot be holomorphically continued through its positive real boundary point R.

*Parameters and scope.* Nonnegative coefficients and finite positive radius; applied to 1/H, together with proved positivity of H on \[0,r\].

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The same nonnegative scalar series is used on its disk of convergence, with its given exact radius. The analytic continuation condition remains local at the positive radius.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* Named at 02:107–110. Precise classical source locator remains unverified; no matching Pringsheim theorem was found in installed Mathlib. Paper invokes Pringsheim without a bibliography locator; exact primary/textbook locator still required before stage-one external acceptance.
:::

:::proof "v5:ext:pringsheim"

Independent external theorem; use only the stated scope and exact literature/library evidence. This report does not prove its actual existence or application. Named at 02:107–110. Precise classical source locator remains unverified; no matching Pringsheim theorem was found in installed Mathlib.

:::

:::proposition "v5:ext:cauchy-coefficient" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.cauchy_coefficient, WP.V5.Task2.Foundations.cauchy_common_disk_moments")
%%%
source := { document := "paper-v5", spans := #[{ page := "20", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Cauchy coefficient bound", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 119, endLine := 133 } }] }
%%%

*Cauchy coefficient bound.*

If f is holomorphic on a neighborhood of the closed disk $`|z|\le R` and $`|f|\le M` there, its Taylor coefficients satisfy $`|[z^n]f|\le MR^{-n}`. A common R>1 gives uniform fixed polynomial coefficient moments.

*Parameters and scope.* One common disk and bound for the whole family before quantifying over n or the real parameter.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.

*Literature.* Mathlib Analysis/Complex/CauchyIntegral.lean and Analytic convergence-radius coefficient infrastructure are reuse candidates; the exact coefficient API still needs matching. The paper uses common analytic disks at 02:119–133.
:::

:::proof "v5:ext:cauchy-coefficient"

Independent external theorem; use only the stated scope and exact literature/library evidence. This report does not prove its actual existence or application. Mathlib Analysis/Complex/CauchyIntegral.lean and Analytic convergence-radius coefficient infrastructure are reuse candidates; the exact coefficient API still needs matching. The paper uses common analytic disks at 02:119–133.

:::

:::proposition "v5:ext:fourier" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.integer_fourier_inversion, WP.V5.Task2.Foundations.integer_characteristic_convolution")
%%%
source := { document := "paper-v5", spans := #[{ page := "21", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Fourier inversion for an integer-valued law", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 143, endLine := 160 } }] }
%%%

*Fourier inversion for an integer-valued law.*

For an integer-valued random variable S with characteristic function $`\varphi_S(t)`,

$$`\Pr(S=m)=\frac1{2\pi}\int_{-\pi}^{\pi}e^{-imt}\varphi_S(t)\,dt\quad(m\in\mathbb Z).`

 For independent sums the characteristic functions multiply. Parameter-uniform local-limit errors are proved for the paper family, not part of this external inversion statement.

*Parameters and scope.* Integer-valued law; absolutely bounded integrand on the compact Fourier interval; iid product identification.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The original integer PMF is recovered by interval integration over one full period. The convolution identity is for the law of the sum under the product of the actual PMFs.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* Paper uses Fourier inversion at 02:143–160 and 04:329–347. Mathlib characteristic-function/independence infrastructure exists; exact lattice inversion match and original textbook locator remain unverified.
:::

:::proof "v5:ext:fourier"

Independent external theorem; use only the stated scope and exact literature/library evidence. This report does not prove its actual existence or application. Paper uses Fourier inversion at 02:143–160 and 04:329–347. Mathlib characteristic-function/independence infrastructure exists; exact lattice inversion match and original textbook locator remain unverified.

:::

:::proposition "v5:ext:dvv" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (uses := "v5:def:intersections")
%%%
source := { document := "paper-v5", spans := #[{ page := "23", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — String dilaton and DVV for actual psi intersections", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 49, endLine := 53 } }] }
%%%

*String dilaton and DVV for actual psi intersections.*

For stable pointed moduli spaces, pure psi intersections satisfy

$$`\langle\tau_0\prod_i\tau_{d_i}\rangle_g=\sum_{j:d_j>0}\langle\tau_{d_j-1}\prod_{i\ne j}\tau_{d_i}\rangle_g,\qquad
\langle\tau_1\prod_i\tau_{d_i}\rangle_g=(2g-2+n)\langle\prod_i\tau_{d_i}\rangle_g.`

They satisfy the DVV pivot identity displayed in Section 4.2, with weighted brackets $`\langle\!\langle\tau_{\mathbf d}\rangle\!\rangle=\prod_i(2d_i+1)!!\langle\tau_{\mathbf d}\rangle`, merger coefficients $`2d_j+1`, and ordered handle/separating coefficients $`1/2`. The bases are $`\langle\tau_0^3\rangle_0=1` and $`\langle\tau_1\rangle_1=1/24`; unstable and wrong-dimension factors vanish, with the exceptional bases handled separately.

Weighted pivot formula reproduced by v5:

$$`\begin{aligned}
\langle\!\langle\tau_{d_1}\tau_{d_2}\cdots\tau_{d_q}\rangle\!\rangle_g
={}&\sum_{j=2}^q(2d_j+1)\,
 \langle\!\langle\tau_{d_1+d_j-1}\textstyle\prod_{i\ne1,j}\tau_{d_i}\rangle\!\rangle_g
 +\frac12\sum_{u+v=d_1-2}
 \langle\!\langle\tau_u\tau_v\tau_{d_2}\cdots\tau_{d_q}\rangle\!\rangle_{g-1}\\
&+\frac12\sum_{u+v=d_1-2}\ \sum_{\substack{g_1+g_2=g\\ I\sqcup J=\{2,\ldots,q\}}}
 \langle\!\langle\tau_u\tau_I\rangle\!\rangle_{g_1}
 \langle\!\langle\tau_v\tau_J\rangle\!\rangle_{g_2}.
\end{aligned}`

*Parameters and scope.* Actual moduli-space psi intersections; stable dimension-compatible terms; no arbitrary recursive model.

*Formalization boundary.* Task2 BLOCKED: The exact classical Prop specification and conditional transport from previously assumed realization laws are now typed. No inhabitant or actual-DM/WP proof of this external theorem is supplied; a bare Prop definition is not associated as a proved theorem.

*Literature.* Witten (1991); Kontsevich (1992); DVV (1991), bibliography entries Witten/Kontsevich/DVV; the precise pivot normalization used is reproduced at source 04-amplitudes.tex:155–170 and normalized in appB:33–50. DGZZBounds (2020), PDF pages 2–3, equations (1)–(2) and displayed dilaton identity, explicitly reproduce all three ordinary identities and cite Kontsevich’s proof.
:::

:::proof "v5:ext:dvv"

Independent external theorem; use only the stated scope and exact literature/library evidence. This report does not prove its actual existence or application. Witten (1991); Kontsevich (1992); DVV (1991), bibliography entries Witten/Kontsevich/DVV; the precise pivot normalization used is reproduced at source 04-amplitudes.tex:155–170 and normalized in appB:33–50.

:::

:::proposition "v5:ext:wp-volume-intersection" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (uses := "v5:def:intersections, v5:def:wp-volume")
%%%
source := { document := "paper-v5", spans := #[{ page := "23", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — WP class identification and boundary-volume polynomial", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 71, endLine := 83 } }] }
%%%

*WP class identification and boundary-volume polynomial.*

With $`m=3g-3+n-|\mathbf d|`, our mixed brackets are

$$`[\tau_{d_1}\cdots\tau_{d_n}]_{g,n}
 =\prod_i(2d_i+1)!!\,4^{|\mathbf d|}\frac{(2\pi^2)^m}{m!}
 \int_{\overline{\mathcal M}_{g,n}}\kappa_1^m\prod_i\psi_i^{d_i}.`

Here $`\kappa_1` is the logarithmic Mumford class, $`\psi_i` is the cotangent class, and $`[\omega_{\mathrm{WP}}]=2\pi^2\kappa_1` \[Wolpert\]; see also \[MZ; Section 2\]. Thus

$$`V_{g,n}(2\mathbf L)=\sum_{|\mathbf d|\le3g-3+n}
 [\tau_{d_1}\cdots\tau_{d_n}]_{g,n}
 \prod_i\frac{L_i^{2d_i}}{(2d_i+1)!}.`

Angle brackets below denote unweighted pure-$`\psi` integrals. Intersections of the wrong dimension and negative-degree amplitudes are zero. Unstable factors in the positive recursion are zero; explicitly specified genus-zero initial derivatives are kept separate.

*Parameters and scope.* Stable (g,n), n≥1, genuine moduli-space classes and labeled nonnegative geodesic boundaries, with the displayed exact factorial normalization.

*Formalization boundary.* Task2 BLOCKED: The exact classical Prop specification and conditional transport from previously assumed realization laws are now typed. No inhabitant or actual-DM/WP proof of this external theorem is supplied; a bare Prop definition is not associated as a proved theorem.

*Literature.* Wolpert (1985) for \[omega\_WP\]=2pi² kappa\_1; Mirzakhani–Zograf (2015), Section 2 equation (2.1), explicitly records the exact V\_g,n(2L) polynomial and attributes it to Mirzakhani. Primary source checked: https://arxiv.org/html/1112.1151 .
:::

:::proof "v5:ext:wp-volume-intersection"

Independent external theorem; use only the stated scope and exact literature/library evidence. This report does not prove its actual existence or application. Wolpert (1985) for \[omega\_WP\]=2pi² kappa\_1; Mirzakhani–Zograf (2015), Section 2 equation (2.1), explicitly records the exact V\_g,n(2L) polynomial and attributes it to Mirzakhani. Primary source checked: https://arxiv.org/html/1112.1151 .

:::

:::proposition "v5:ext:mixed-transform" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (uses := "v5:def:intersections")
%%%
source := { document := "paper-v5", spans := #[{ page := "23", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Mixed kappa to psi transform", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 84, endLine := 98 } }] }
%%%

*Mixed kappa to psi transform.*

$$`\frac{[\tau_{d_1}\cdots\tau_{d_n}]_{g,n}}
 {4^D(2\pi^2)^m}
=\prod_i(2d_i+1)!!
\sum_{\substack{\ell_k\ge0,\ k\ge2\\
                 \sum_{k\ge2}(k-1)\ell_k=m}}
\left\langle\tau_{\mathbf d}\prod_{k\ge2}\tau_k^{\ell_k}\right\rangle_g
\prod_{k\ge2}\frac{((-1)^k/(k-1)!)^{\ell_k}}{\ell_k!}.`

*Parameters and scope.* Every stable (g,n), nonnegative degree tuple with D≤3g−3+n; logarithmic kappa\_1 and exact factorial/sign normalization.

*Formalization boundary.* Task2 BLOCKED: The exact classical Prop specification and conditional transport from previously assumed realization laws are now typed. No inhabitant or actual-DM/WP proof of this external theorem is supplied; a bare Prop definition is not associated as a proved theorem.

*Literature.* Kaufmann–Manin–Zagier (1996), Higher Weil–Petersson volumes; Liu–Xu (2014), A remark on Mirzakhani’s asymptotic formulae. Paper gives the precise specialization (4.4); exact original theorem locator still requires a source check.
:::

:::proof "v5:ext:mixed-transform"

Independent external theorem; use only the stated scope and exact literature/library evidence. This report does not prove its actual existence or application. Kaufmann–Manin–Zagier (1996), Higher Weil–Petersson volumes; Liu–Xu (2014), A remark on Mirzakhani’s asymptotic formulae. Paper gives the precise specialization (4.4); exact original theorem locator still requires a source check.

:::

:::proposition "v5:ext:optional-stopping" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.Probability.bounded_optional_stopping")
%%%
source := { document := "paper-v5", spans := #[{ page := "30", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Bounded optional stopping", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 183, endLine := 198 } }] }
%%%

*Bounded optional stopping.*

An integrable supermartingale sampled at a bounded stopping time has expected stopped value at most its initial expectation. Applied to an excursion of $`2^{Z_t}`, stop at the exit or at the finite initial-complexity horizon; the state space and horizon are finite.

*Parameters and scope.* Adapted and integrable finite-horizon process, bounded stopping times ordered almost surely. The actual excursion process must still be constructed.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.

*Literature.* Mathlib Probability/Martingale/OptionalStopping.lean, MeasureTheory.Submartingale.expected\_stoppedValue\_mono (apply to the negative supermartingale); statement and boundedness hypotheses inspected.
:::

:::proof "v5:ext:optional-stopping"

Independent external theorem; use only the stated scope and exact literature/library evidence. This report does not prove its actual existence or application. Mathlib Probability/Martingale/OptionalStopping.lean, MeasureTheory.Submartingale.expected\_stoppedValue\_mono (apply to the negative supermartingale); statement and boundedness hypotheses inspected.

:::

:::proposition "v5:ext:gamma-integer" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "Real.Gamma_nat_eq_factorial")
%%%
source := { document := "paper-v5", spans := #[{ page := "32", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Integer Gamma factorial identity", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 345, endLine := 350 } }] }
%%%

*Integer Gamma factorial identity.*

For every integer $`n\ge0`,

$$`\Gamma(n+1)=n!.`

 Hence for positive integer arguments the exact Gamma quotient equals the corresponding factorial quotient; this is an equality, with no asymptotic hypothesis.

*Parameters and scope.* Exact positive-integer Gamma/factorial normalization only.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.

*Literature.* Mathlib Analysis/SpecialFunctions/Gamma/Basic.lean, Real.Gamma\_nat\_eq\_factorial; exact statement inspected.
:::

:::proof "v5:ext:gamma-integer"

Independent external theorem; use only the stated scope and exact literature/library evidence. This report does not prove its actual existence or application. Mathlib Analysis/SpecialFunctions/Gamma/Basic.lean, Real.Gamma\_nat\_eq\_factorial; exact statement inspected.

:::

:::proposition "v5:ext:kdv" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.External.integrated_first_kdv, WP.External.first_kdv_descendants, WP.V5.Task2.Foundations.formal_kw_first_kdv") (uses := "v5:def:intersections")
%%%
source := { document := "paper-v5", spans := #[{ page := "35", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Integrated Kontsevich–Witten KdV identity", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 88, endLine := 99 } }] }
%%%

*Integrated Kontsevich–Witten KdV identity.*

The actual Kontsevich–Witten free energy satisfies the formal identity

$$`F_{01}=\frac12F_{00}^{\,2}+\frac1{12}F_{0000}.`

 Coefficient extraction in genus and further string derivatives are permitted as formal-series operations.

*Parameters and scope.* Full formal free energy with its standard genus-zero initial terms; do not apply the positive stable-amplitude recursion to unstable initial derivatives.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Under the explicit numerical PsiTheory P, the specified finite intersection/amplitude model is used. Actual common DM/WP realization and identification remain separate and blocked; no realization follows from declaring P.

*Literature.* Kontsevich (1992); Itzykson–Zuber, hep-th/9201001, Sections 3–5. Paper records the precise identity at 06-marked-ratios.tex:88–90.
:::

:::proof "v5:ext:kdv"

Independent external theorem; use only the stated scope and exact literature/library evidence. This report does not prove its actual existence or application. Kontsevich (1992); Itzykson–Zuber, hep-th/9201001, Sections 3–5. Paper records the precise identity at 06-marked-ratios.tex:88–90.

:::

:::proposition "v5:ext:stirling" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.External.gamma_finite_product, Real.Gamma_nat_eq_factorial, WP.V5.Task2.Foundations.stirling_first_relative_remainder")
%%%
source := { document := "paper-v5", spans := #[{ page := "37", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Stirling and Gamma finite-product inputs", text := some { path := "source/arxiv-v5/06-marked-ratios.tex", startLine := 201, endLine := 209 } }] }
%%%

*Stirling and Gamma finite-product inputs.*

For positive integers n,

$$`n!=\sqrt{2\pi n}(n/e)^n(1+O(n^{-1})).`

 For every positive integer h, $`\Gamma(h)=(h-1)!`, and positive Gamma shifts satisfy the exact functional equation and finite products. Only fixed-order control is included here.

*Parameters and scope.* n→∞ through positive integers; finite fixed Gamma shifts. No growing-order Binet/Gevrey remainder is assumed.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.

*Literature.* Mathlib Analysis/SpecialFunctions/Stirling.lean: Stirling.factorial\_isEquivalent\_stirling gives leading equivalence; Real.Gamma\_nat\_eq\_factorial and Gamma recurrence are exact. The O(1/n) remainder required here is stronger than the found equivalence and still needs a precise proof/library match.
:::

:::proof "v5:ext:stirling"

Independent external theorem; use only the stated scope and exact literature/library evidence. This report does not prove its actual existence or application. Mathlib Analysis/SpecialFunctions/Stirling.lean: Stirling.factorial\_isEquivalent\_stirling gives leading equivalence; Real.Gamma\_nat\_eq\_factorial and Gamma recurrence are exact. The O(1/n) remainder required here is stronger than the found equivalence and still needs a precise proof/library match.

:::

:::proposition "v5:ext:fixed-cusps" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.fixed_cusp_classical_expansion") (uses := "v5:def:wp-volume")
%%%
source := { document := "paper-v5", spans := #[{ page := "42", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Fixed-cusp volume expansion with unspecified constant", text := some { path := "source/arxiv-v5/07-leading-term.tex", startLine := 281, endLine := 286 } }] }
%%%

*Fixed-cusp volume expansion with unspecified constant.*

There is one universal constant $`C>0` such that, for every fixed $`n\ge0` and every fixed order $`k`,

$$`V_{g,n}=C\frac{(2g-3+n)!(4\pi^2)^{2g-3+n}}{\sqrt g}\left(1+\sum_{j=1}^kc_n^{(j)}g^{-j}+O_{n,k}(g^{-k-1})\right).`

 The $`c_n^{(j)}` are effectively computable polynomials of degree $`2j`. The constant C is not specified by this external theorem.

*Parameters and scope.* Each n and order fixed before g→∞; no uniformity for n growing with g and no imported value C=1/sqrt(pi).

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial registration recorded the statements before their proofs. Under the explicit numerical PsiTheory P, the specified finite intersection/amplitude model is used. Actual common DM/WP realization and identification remain separate and blocked; no realization follows from declaring P.

*Literature.* Mirzakhani–Zograf (2015), Theorem 1.2 and Remark 1.3, arXiv:1112.1151; https://arxiv.org/html/1112.1151 . Theorem 3.2(ii) bracket differences, when needed downstream, are a distinct component and do not imply the normalization constant.
:::

:::proof "v5:ext:fixed-cusps"

Independent external theorem; use only the stated scope and exact literature/library evidence. This report does not prove its actual existence or application. Mirzakhani–Zograf (2015), Theorem 1.2 and Remark 1.3, arXiv:1112.1151; https://arxiv.org/html/1112.1151 . Theorem 3.2(ii) bracket differences, when needed downstream, are a distinct component and do not imply the normalization constant.

:::

:::proposition "v5:ext:lagrange-inversion" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.formal_lagrange_inversion")
%%%
source := { document := "paper-v5", spans := #[{ page := "44", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Formal Lagrange inverse coefficient identity", text := some { path := "source/arxiv-v5/09-extraction.tex", startLine := 63, endLine := 66 } }] }
%%%

*Formal Lagrange inverse coefficient identity.*

If $`X(y)=y+O(y^2)` is a formal series over a characteristic-zero field and $`Y` its compositional inverse, then for every $`k\ge1`, $`[x^k]Y(x)=\frac1k[y^{k-1}](y/X(y))^k`. Analytic convergence is a separate obligation.

*Parameters and scope.* Exactly the objects and parameter domain of the independent external statement above; no extra stable-amplitude hypothesis is introduced. All constants and scope restrictions are retained in the statement. Any missing precise library/source locator is explicitly marked verification-pending. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The original characteristic-zero formal power-series inverse has the asserted coefficients. The proof uses formal coefficient extraction with no analytic radius assumption.
:::

:::proof "v5:ext:lagrange-inversion"

Stanley, Enumerative Combinatorics volume2, Theorem5.4.2, equation5.53, specialized to the first power of the inverse series. The exact characteristic-zero hypothesis and coefficient formula were checked in the publisher preview search extract.

:::

:::proposition "v5:ext:mgf-continuity" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.Repr.mgf_continuity_with_explicit_conditions, WP.V5.Task2.HigherOrder.Repr.lawMGF, WP.V5.Task2.HigherOrder.Repr.UniformExponentialLawTails, WP.V5.Task2.HigherOrder.Repr.UniformLawExponentialIntegrability")
%%%
source := { document := "paper-v5", spans := #[{ page := "45", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Weak convergence from converging real moment generating functions", text := some { path := "source/arxiv-v5/09-extraction.tex", startLine := 138, endLine := 145 } }] }
%%%

*Weak convergence from converging real moment generating functions.*

For probability laws whose moment generating functions converge on a real neighborhood of zero to the finite mgf of a uniquely identified law, with exponential tightness and uniform integrability on slightly larger arguments, weakly convergent subsequential limits share that mgf and therefore the laws converge weakly. The paper proves the tightness/UI bounds for its own family.

*Parameters and scope.* Exactly the objects and parameter domain of the independent external statement above; no extra stable-amplitude hypothesis is introduced. All constants and scope restrictions are retained in the statement. Any missing precise library/source locator is explicitly marked verification-pending. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The original exponential tail bounds give tightness, and uniform integrability identifies every weak subsequential limit through its actual exponential integrals. The original explicit law-uniqueness hypothesis remains in the exact declaration.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.
:::

:::proof "v5:ext:mgf-continuity"

Classical mgf uniqueness/continuity mechanism; the precise library or textbook statement with all hypotheses remains to be selected. This input does not include the paper-specific real tilt estimate.

:::

:::proposition "v5:ext:fixed-cusp-first-coefficient" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.Repr2.fixedCuspFirstCoefficient, WP.V5.Task2.HigherOrder.Repr2.fixed_cusp_first_coefficient_complete")
%%%
source := { document := "paper-v5", spans := #[{ page := "53", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Proved fixed-cusp first coefficient anchoring unmarked sharpness", text := some { path := "source/arxiv-v5/11-absolute.tex", startLine := 69, endLine := 87 } }] }
%%%

*Proved fixed-cusp first coefficient anchoring unmarked sharpness.*

In the MZ factorial leading normalization, the fixed-two-cusp first coefficient is $`c^{(1)}_2=1/12+1/(6\pi^2)`. It follows from Liu–Xu Theorem1.3 at $`t=1` after the source’s Gamma-ratio correction $`3/16`; the fixed-n cusp-ratio expansion gives $`c^{(1)}_{n+1}-c^{(1)}_n=2/\pi^2-1/4-n/\pi^2` for $`n=0,1`. This yields $`c^{(1)}_0=7/12-17/(6\pi^2)`.

*Parameters and scope.* Exactly the objects and parameter domain of the independent external statement above; no extra stable-amplitude hypothesis is introduced. All constants and scope restrictions are retained in the statement. Any missing precise library/source locator is explicitly marked verification-pending. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Lean derives the coefficient for the given PsiTheory from the marked first correction and the fixed-mark ratio expansion. This derivation depends on the registered GIKM result. It supplies no geometric realization of PsiTheory.
:::

:::proof "v5:ext:fixed-cusp-first-coefficient"

Normalize the first correction at two marks, then apply the ratio expansion twice to descend to one and zero marks. Match the resulting coefficients with the stated normalization.

:::

:::proposition "v5:ext:dilaton-volume-polynomial" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.Repr.complex_dilaton_volume_polynomial, WP.V5.Task2.HigherOrder.Repr.complexBoundaryVolume, WP.V5.Task2.HigherOrder.Repr.complexBoundaryVolume_real")
%%%
source := { document := "paper-v5", spans := #[{ page := "55", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Do–Norbury dilaton at the imaginary boundary", text := some { path := "source/arxiv-v5/11-absolute.tex", startLine := 195, endLine := 210 } }] }
%%%

*Do–Norbury dilaton at the imaginary boundary.*

For stable WP volume polynomials, the dilaton specialization is $`\partial_L V_{g,1}(2\pi i)=2\pi i(2g-2)V_{g,0}`. In the general Do–Norbury theorem the other boundary variables remain present; here only the unmarked reduction is used.

*Parameters and scope.* Exactly the objects and parameter domain of the independent external statement above; no extra stable-amplitude hypothesis is introduced. All constants and scope restrictions are retained in the statement. Any missing precise library/source locator is explicitly marked verification-pending. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The dilaton derivative of the original finite geometric complex-length volume polynomial has the exact cusp-volume normalization at the physical imaginary length.

Independent classical cross-check. The paper uses its internal recursion derivation (TL12) instead; no duplicate proof edge is asserted.
:::

:::proof "v5:ext:dilaton-volume-polynomial"

Do and Norbury, Weil–Petersson volumes and cone surfaces, Theorem2; primary arXiv math/0603406 checked. TL12 supplies the internal recursion derivation, so this independent citation is background where that derivation is already present.

:::

:::theorem "v5:ext:nef-cotangent" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "59", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Nef cotangent classes on stable-curve compactifications", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 85, endLine := 88 } }] }
%%%

*Nef cotangent classes on stable-curve compactifications.*

The logarithmic relative dualizing class $`\omega_\pi(\Sigma)` on the universal stable pointed curve is nef (and big); its identification with the additional cotangent class supplies nefness in characteristic zero. Semiampleness in characteristic zero is not asserted.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* Task2 BLOCKED: Existing one-point NefIntersectionCalculus/OnePointNefRealization fields expose numerical intersection implications, not the full external theorem on actual universal stable curves/projective rational divisors. Associating a structure projection would omit the geometric construction and common finite-cover normalization. Required definitions: Actual stable pointed universal curve and coarse/family finite covers Rational divisor intersection theory on projective varieties/stacks Log relative dualizing and cotangent class identification Kappa pushforward and common positive finite-cover degree

*Literature.* [Keel — Theorem 0.4, PDF page 3 — Primary-source theorem read; characteristic restriction applies only to semiampleness.](https://arxiv.org/pdf/math/9901149)
:::

:::proof "v5:ext:nef-cotangent"

Independent input; no proof of the paper-specific application is asserted.

:::

:::theorem "v5:ext:nef-kappa-pushforward" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "59", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Logarithmic kappa pushforward and nef transfer", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 89, endLine := 98 } }] }
%%%

*Logarithmic kappa pushforward and nef transfer.*

For the forgetful stable universal curve, $`\kappa_1=\pi_*(\psi_{n+1}^2)`. This gives nefness on the coarse space after a finite family cover: the intersection with a complete curve is the square of a pulled-back nef divisor on its universal surface, with common positive finite-cover degree factors.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* Task2 BLOCKED: Existing one-point NefIntersectionCalculus/OnePointNefRealization fields expose numerical intersection implications, not the full external theorem on actual universal stable curves/projective rational divisors. Associating a structure projection would omit the geometric construction and common finite-cover normalization. Required definitions: Actual stable pointed universal curve and coarse/family finite covers Rational divisor intersection theory on projective varieties/stacks Log relative dualizing and cotangent class identification Kappa pushforward and common positive finite-cover degree

*Literature.* [AC — Section 1, equations (1.5)–(1.7), PDF pp.4–6; exact identity/normalization recorded in WPFormalization/External/NefIntersection.lean — Existing audited local classical input inspected; finite-cover/coarse transfer remains an explicit geometric obligation.](https://arxiv.org/abs/alg-geom/9406008)
:::

:::proof "v5:ext:nef-kappa-pushforward"

Independent input; no proof of the paper-specific application is asserted.

:::

:::theorem "v5:ext:nef-teissier" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high")
%%%
source := { document := "paper-v5", spans := #[{ page := "59", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Nef Khovanskii–Teissier mixed-intersection inequalities", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 99, endLine := 104 } }] }
%%%

*Nef Khovanskii–Teissier mixed-intersection inequalities.*

For nef rational divisor classes A,B on a projective d-dimensional variety, $`(\int A^{d-k}B^k)^2\ge(\int A^{d-k+1}B^{k-1})(\int A^{d-k-1}B^{k+1})` for $`1\le k<d`. Applying this to moduli stacks requires the common positive finite-cover factor, not an arbitrary numerical log-concavity field.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* Task2 BLOCKED: Existing one-point NefIntersectionCalculus/OnePointNefRealization fields expose numerical intersection implications, not the full external theorem on actual universal stable curves/projective rational divisors. Associating a structure projection would omit the geometric construction and common finite-cover normalization. Required definitions: Actual stable pointed universal curve and coarse/family finite covers Rational divisor intersection theory on projective varieties/stacks Log relative dualizing and cotangent class identification Kappa pushforward and common positive finite-cover degree

*Literature.* [BFJ — Theorem 2.15, arXiv:math/0608260v2, PDF p.15; positive products agree with ordinary products for nef classes — Primary-source theorem and following log-concavity sentence inspected.](https://arxiv.org/pdf/math/0608260) Laz — Section 1.6 — Paper-cited secondary locator.
:::

:::proof "v5:ext:nef-teissier"

Independent input; no proof of the paper-specific application is asserted.

:::

:::theorem "v5:ext:mz-bracket-difference" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.mirzakhani_zograf_one_marking_difference, WP.bracket_differences")
%%%
source := { document := "paper-v5", spans := #[{ page := "59", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Fixed-marking absolute bracket differences", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 106, endLine := 113 } }] }
%%%

*Fixed-marking absolute bracket differences.*

For k>=1 the fixed-marking estimate is $`0\le b_{g,k}-b_{g,k+1}\le16((k+1)V_{g,0}+kV_{g-1,2})` in the one-marking normalization. The fixed-degree k=0 estimate is separately $`1-b_{g,1}/V_{g,1}=O(g^{-1})`; fixed-marking volume ratios are required to obtain a uniform normalized C(k+1)/g bound.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial registration recorded the statements before their proofs. Conditional numerical PsiTheory / explicitly supplied classical WP geometry and intersection realization only. No actual moduli instance or joint geometry is constructed; finite KMZ/WP polynomial data are classical normalization assumptions, not new asymptotic fields.

*Literature.* [MZ — Theorem 3.2(ii), PDF p.9; k=0 from Theorem 3.2(i) — Primary-source bounds and fixed k,n quantifiers inspected.](https://arxiv.org/pdf/1112.1151)
:::

:::proof "v5:ext:mz-bracket-difference"

Independent input; no proof of the paper-specific application is asserted.

:::

:::proposition "v5:eq:C9" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.coefficientParentScale, WP.Task2.CoefficientsWindows.coefficient_parent_volume_scale")
%%%
source := { document := "paper-v5", spans := #[{ page := "59", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C9", citation := "13.9 — The fixed-marking parent-volume scale", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 117, endLine := 121 } }] }
%%%

*13.9 — The fixed-marking parent-volume scale.*

$`V_{g,1}\asymp g^{-1/2}\Gamma(2g-1)(4\pi^2)^{2g-2}`. Only the upper bound is used in the bottom proof.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. Conditional numerical PsiTheory / explicitly supplied classical WP geometry and intersection realization only. No actual moduli instance or joint geometry is constructed; finite KMZ/WP polynomial data are classical normalization assumptions, not new asymptotic fields.

*Literature.* [MZ — Fixed-marking leading volume asymptotic; reused canonical v5:ext:fixed-cusps](https://arxiv.org/pdf/1112.1151)
:::

:::proof "v5:eq:C9" (uses := "v5:ext:fixed-cusps")

The classical fixed-marking leading volume asymptotic.

:::

:::proposition "v5:ext:hadamard-order-half" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.hadamard_order_half")
%%%
source := { document := "paper-v5", spans := #[{ page := "110", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Genus-zero product for order-one-half entire functions", text := some { path := "source/arxiv-v5/appA-kernel-proofs.tex", startLine := 46, endLine := 54 } }] }
%%%

*Genus-zero product for order-one-half entire functions.*

Let f be an entire function of order 1/2, with f(0) nonzero, and let its nonzero zeros be listed with multiplicity as $`\rho_j`. Then

$$`f(z)=f(0)\prod_j(1-z/\rho_j),`

 with locally uniform genus-zero canonical product and no nonconstant exponential factor.

*Parameters and scope.* Order 1/2 and f(0)≠0; zero location and growth must be proved for each actual kernel.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The original entire function at exact order one half has its genus-zero product with the original zero multiplicities and uniform convergence on every closed ball.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* Invoked at appA:52–54,97,127–129. Exact classical Hadamard factorization locator remains unverified. Mathlib Analysis/Complex/Hadamard.lean is the three-lines theorem, not this product theorem.
:::

:::proof "v5:ext:hadamard-order-half"

Independent external theorem; use only the stated scope and exact literature/library evidence. This report does not prove its actual existence or application. Invoked at appA:52–54,97,127–129. Exact classical Hadamard factorization locator remains unverified. Mathlib Analysis/Complex/Hadamard.lean is the three-lines theorem, not this product theorem.

:::

:::proposition "v5:ext:rouche" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.rouche_disk")
%%%
source := { document := "paper-v5", spans := #[{ page := "111", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Rouche zero-count comparison", text := some { path := "source/arxiv-v5/appA-kernel-proofs.tex", startLine := 81, endLine := 97 } }] }
%%%

*Rouche zero-count comparison.*

If f and g are holomorphic on a neighborhood of the closed disk and $`|g-f|<|f|` on its boundary, they have equal total numbers of zeros in the open disk, counted with multiplicity.

*Parameters and scope.* Closed disk analyticity, strict boundary inequality, boundary nonvanishing; the paper must provide the large-circle estimate and real-zero count.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Exact classical disk zero count with multiplicities for functions analytic near the closed disk. The strict original boundary inequality is unchanged. The finite natural count equals the actual meromorphic divisor sum, and the argument principle proves the equality using standard logical axioms.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.

*Literature.* Named at appA:88–91; exact trusted textbook theorem locator and Lean zero-count formulation remain to be verified. No matching Rouché theorem found in the installed Mathlib search.
:::

:::proof "v5:ext:rouche"

Independent external theorem; use only the stated scope and exact literature/library evidence. This report does not prove its actual existence or application. Named at appA:88–91; exact trusted textbook theorem locator and Lean zero-count formulation remain to be verified. No matching Rouché theorem found in the installed Mathlib search.

:::

:::proposition "v5:ext:analytic-implicit" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.analytic_implicit_complex")
%%%
source := { document := "paper-v5", spans := #[{ page := "112", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Local analytic implicit function theorem", text := some { path := "source/arxiv-v5/appA-kernel-proofs.tex", startLine := 165, endLine := 181 } }] }
%%%

*Local analytic implicit function theorem.*

If F is analytic near a point (y,t) with F(y,t)=0 and nonzero partial derivative in t, its zero set locally has a unique analytic branch t=T(y). A compact parameter interval admits compatible local branches when uniqueness has been established.

*Parameters and scope.* Local analytic F and invertible t derivative; actual root uniqueness and endpoint division-removability must be established in the paper proof.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.

*Literature.* Mathlib Analysis/Calculus/InverseFunctionTheorem/Analytic.lean, Analysis/Analytic/Inverse.lean and implicit-function infrastructure are candidates; the scalar branch packaging remains to be matched. Used at appA:179–181 and 07:220–224.
:::

:::proof "v5:ext:analytic-implicit"

Independent external theorem; use only the stated scope and exact literature/library evidence. This report does not prove its actual existence or application. Mathlib Analysis/Calculus/InverseFunctionTheorem/Analytic.lean, Analysis/Analytic/Inverse.lean and implicit-function infrastructure are candidates; the scalar branch packaging remains to be matched. Used at appA:179–181 and 07:220–224.

:::

:::proposition "v5:ext:one-point" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.one_point") (uses := "v5:def:intersections")
%%%
source := { document := "paper-v5", spans := #[{ page := "113", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Classical one-point psi formula", text := some { path := "source/arxiv-v5/appB-primitive-bounds.tex", startLine := 14, endLine := 18 } }] }
%%%

*Classical one-point psi formula.*

For every integer $`g\ge1`,

$$`\langle\tau_{3g-2}\rangle_g=\frac1{24^g g!}.`

*Parameters and scope.* Genus g≥1, one marking, top degree 3g−2.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Under the explicit numerical PsiTheory P, the specified finite intersection/amplitude model is used. Actual common DM/WP realization and identification remain separate and blocked; no realization follows from declaring P.

*Literature.* Classical Witten–Kontsevich one-point formula, explicitly stated as an external input at appB:14–16; the original proof theorem locator is not supplied by v5. DGZZBounds (2020), Section 1.1, equation (3), PDF page 4, repeats the exact one-point formula and attributes it to Witten.
:::

:::proof "v5:ext:one-point"

Independent external theorem; use only the stated scope and exact literature/library evidence. This report does not prove its actual existence or application. Classical Witten–Kontsevich one-point formula, explicitly stated as an external input at appB:14–16; the original proof theorem locator is not supplied by v5.

:::

:::proposition "v5:ext:two-point" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.two_point, WP.pure_one_zero_one_point") (uses := "v5:def:intersections, v5:eq:H4")
%%%
source := { document := "paper-v5", spans := #[{ page := "115", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Published two-point upper bound", text := some { path := "source/arxiv-v5/appB-primitive-bounds.tex", startLine := 124, endLine := 133 } }] }
%%%

*Published two-point upper bound.*

For $`g\ge1` and $`d_1,d_2\in\mathbb N` with $`d_1+d_2=3g-1`,

$$`C_g(d_1,d_2)\le C_g(0,3g-1)=\frac{6g-1}{6g-3}C_g(3g-2).`

 The comparison inequality is the imported two-point input; its endpoint equality is obtained by string and the one-point formula.

*Parameters and scope.* Nonnegative two degrees, genus≥1, top dimension, normalization H4; the 1/pi endpoint limit is proved using Stirling, not imported as the paper’s endpoint normalization.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Under the explicit numerical PsiTheory P, the specified finite intersection/amplitude model is used. Actual common DM/WP realization and identification remain separate and blocked; no realization follows from declaring P.

*Literature.* DGZZ, Masur–Veech volumes… (Duke Math. J. 170, 2021); quoted in DGZZBounds, Uniform Lower Bound… SIGMA 16 (2020), 086, equation (6). Primary publisher URL https://sigma-journal.com/2020/086/sigma20-086.pdf .
:::

:::proof "v5:ext:two-point"

Independent external theorem; use only the stated scope and exact literature/library evidence. This report does not prove its actual existence or application. DGZZ, Masur–Veech volumes… (Duke Math. J. 170, 2021); quoted in DGZZBounds, Uniform Lower Bound… SIGMA 16 (2020), 086, equation (6). Primary publisher URL https://sigma-journal.com/2020/086/sigma20-086.pdf .

:::

:::proposition "v5:ext:painleve-fixed-order" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.painleve_fixed_order")
%%%
source := { document := "paper-v5", spans := #[{ page := "119", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Classical fixed-order zero-instanton asymptotics", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 313, endLine := 322 } }, { citation := "Source convention or proof step — Classical fixed-order zero-instanton asymptotics", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1281, endLine := 1285 } }] }
%%%

*Classical fixed-order zero-instanton asymptotics.*

Use $`-u^{\prime\prime}/6+u^2=Z`, $`\mathfrak a=8\sqrt3/5`, $`S_1=-i3^{1/4}/(2\sqrt\pi)`, $`\nu_g=2g-1/2`, $`Z_g=(\pi i/S_1)\mathfrak a^{\nu_g}u_{g,0}/\Gamma(\nu_g)` and $`v_j=\mathfrak a^ju_{j,1}`, $`v_0=1`. For each fixed integer $`K\ge0`, as $`g\to\infty`, $`Z_g=\sum_{j=0}^K v_j\Gamma(\nu_g-j)/\Gamma(\nu_g)+O_K(g^{-K-1})`. Constants may depend on K; no order-uniform factorial remainder is included. At $`K=1` the source-derived $`v_1=-1/8` gives $`Z_g=1-1/(8(\nu_g-1))+O(g^{-2})`.

*Parameters and scope.* Original GIKM zero/one-instanton formal coefficients with normalized leading u0,0=u0,1=1; genus g tends to infinity, while truncation order K is fixed. For every fixed K there is a K-dependent asymptotic constant and genus threshold. There is no claim uniform over K or a linear-order truncation range.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:ext:painleve-fixed-order"

Independent classical input: GIKM arXiv1002.3634v3 Section2.3 equations2.40–2.45, especially2.43 and2.45. The primary text explicitly says the expansion order is arbitrary but fixed and error constants depend on it. The new paper separately derives the uniform Gevrey estimate.

:::

:::proposition "v5:ext:stirling-fixed-order" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.fixed_order_stirling")
%%%
source := { document := "paper-v5", spans := #[{ page := "119", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Classical fixed-order Stirling and shifted log-Gamma expansions", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 313, endLine := 346 } }, { citation := "Source convention or proof step — Classical fixed-order Stirling and shifted log-Gamma expansions", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 466, endLine := 478 } }, { citation := "Source convention or proof step — Classical fixed-order Stirling and shifted log-Gamma expansions", text := some { path := "source/arxiv-v5/10-sharp-extraction.tex", startLine := 73, endLine := 78 } }] }
%%%

*Classical fixed-order Stirling and shifted log-Gamma expansions.*

Let $`B_m` and $`B_m(a)` be the Bernoulli numbers and polynomials defined formally by

$$`\frac{t e^{at}}{e^t-1}=\sum_{m\ge0}B_m(a)\frac{t^m}{m!},\qquad B_m=B_m(0).`

For each fixed integer $`K\ge0` there is $`C_K>0` such that, for every real $`x\ge1`,

$$`\left|\log\Gamma(x)-(x-\tfrac12)\log x+x-\tfrac12\log(2\pi)-\sum_{r=1}^K\frac{B_{2r}}{2r(2r-1)x^{2r-1}}\right|\le C_K x^{-2K-1}.`

Put $`\Gamma^*(x)=\Gamma(x)e^x/(\sqrt{2\pi}x^{x-1/2})` and define the formal coefficients

$$`g_j=[t^j]\exp\!\left(\sum_{r\ge1}\frac{B_{2r}}{2r(2r-1)}t^{2r-1}\right),\qquad s_j=[t^j]\exp\!\left(-\sum_{r\ge1}\frac{B_{2r}}{2r(2r-1)}t^{2r-1}\right).`

For each fixed $`K\ge0` there are $`D_K,E_K>0` such that, for all $`x\ge1`,

$$`\left|\Gamma^*(x)-\sum_{j=0}^K g_jx^{-j}\right|\le D_Kx^{-K-1},\qquad\left|\Gamma^*(x)^{-1}-\sum_{j=0}^K s_jx^{-j}\right|\le E_Kx^{-K-1}.`

Thus $`g_0=s_0=1`, $`g_1=1/12`, $`s_1=-1/12`, $`g_2=s_2=1/288`. For a fixed real shift $`a` and fixed $`K\ge0`, there is $`C_{K,a}>0` such that, for every $`x\ge\max(1,1-a)`,

$$`\left|\log\Gamma(x+a)-(x+a-\tfrac12)\log x+x-\tfrac12\log(2\pi)-\sum_{m=1}^K\frac{(-1)^{m+1}B_{m+1}(a)}{m(m+1)x^m}\right|\le C_{K,a}x^{-K-1}.`

The order and shift are fixed before the constants. No bound on how $`C_K,D_K,E_K,C_{K,a}` grow with $`K` or $`a` is included. No convergence of either formal coefficient series or simultaneous order-uniform application to the paper's models is asserted.

*Parameters and scope.* K is a nonnegative integer, fixed first. x is real and at least one. For the shifted clause, a is fixed real and x≥max(1,1−a), ensuring x+a≥1.

*Formalization boundary.* Lean proves all four fixed-order estimates, including the expansion for a fixed real shift. The constants may depend on the order and the shift.

*Literature.* [NIST DLMF, Section 5.11(i) — Equations 5.11.1 and 5.11.8; positive-real specialization of the sector |ph z|≤pi−delta; the shift in 5.11.8 is fixed — Exact Bernoulli denominators, powers, shift sign and fixed-shift condition read in the primary page.](https://dlmf.nist.gov/5.11#i) [NIST DLMF, Section 5.11(ii) — Positive-real first-neglected-term statement for 5.11.1; scaled-Gamma remainder equations 5.11.10–5.11.11, with the stated K=1 exception — Primary remainder conditions checked. This record deliberately retains only arbitrary fixed-order constants, rather than importing a paper-specific simultaneous Gevrey conclusion.](https://dlmf.nist.gov/5.11#ii) [NIST DLMF — Equation 5.11.4, first scaled-Gamma coefficients — g0=1,g1=1/12,g2=1/288 read directly; reciprocal signs follow by finite formal inversion.](https://dlmf.nist.gov/5.11.E4)
:::

:::proof "v5:ext:stirling-fixed-order"

The log-Gamma Bernoulli series is NIST DLMF 5.11.1, with the positive-real remainder statement in Section 5.11(ii). The scaled-Gamma series and remainder are 5.11.3 and 5.11.10–5.11.11; only a fixed-order constant is retained. Formal exponentiation identifies its coefficients; fixed finite reciprocal expansion gives s\_j. The shifted log-Gamma expansion is 5.11.8 for fixed shift. Restriction to positive real arguments removes complex-log branch issues; compact remaining intervals extend fixed-order asymptotic bounds to the stated lower threshold.

:::

:::proposition "v5:ext:painleve-leading" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.External.painleve_leading_error, WP.External.normalizedZeroInstanton, WP.External.painleveAction, WP.External.stokesAmplitude")
%%%
source := { document := "paper-v5", spans := #[{ page := "138", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Leading zero-instanton Painleve I asymptotic", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1272, endLine := 1284 } }] }
%%%

*Leading zero-instanton Painleve I asymptotic.*

For the uniquely normalized formal solution $`u(Z)=Z^{1/2}\sum_{g\ge0}u_{g,0}Z^{-5g/2}` of $`-u^{\prime\prime}/6+u^2=Z`, $`u_{0,0}=1`, let $`\mathfrak a=8\sqrt3/5`. Then

$$`u_{g,0}=-\frac{3^{1/4}}{2\pi^{3/2}}\mathfrak a^{-2g+1/2}\Gamma(2g-1/2)(1+O(g^{-1})).`

 Equivalently, with $`S_1=-i3^{1/4}/(2\sqrt\pi)`, the normalized $`Z_g=(\pi i/S_1)\mathfrak a^{2g-1/2}u_{g,0}/\Gamma(2g-1/2)` satisfies $`Z_g=1+O(g^{-1})`.

*Parameters and scope.* Only the leading fixed-order asymptotic is imported. No remainder uniform in a growing expansion order is asserted.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial proof depended on unproved inputs. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.

*Literature.* GIKM, arXiv:1002.3634v3, Section 2.3 equation (2.39), with conventions (1.1)–(1.6); based on Joshi–Kitaev and Kapaev Stokes data. Primary source checked: https://arxiv.org/html/1002.3634v3 .
:::

:::proof "v5:ext:painleve-leading"

Independent external theorem; use only the stated scope and exact literature/library evidence. This report does not prove its actual existence or application. GIKM, arXiv:1002.3634v3, Section 2.3 equation (2.39), with conventions (1.1)–(1.6); based on Joshi–Kitaev and Kapaev Stokes data. Primary source checked: https://arxiv.org/html/1002.3634v3 .

:::

:::proposition "v5:ext:painleve-borel" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.External.PainleveAnalytic.CCHData, WP.External.PainleveAnalytic.exists_cch_data, WP.Analysis.actualNativeH_nativeSmall, WP.Analysis.actualNativeH_cch_parameter_zero, WP.Analysis.actualNativeH_eq_lateral_sum, WP.Analysis.actualNativeH_jump_rescaling")
%%%
source := { document := "paper-v5", spans := #[{ page := "138", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Classical lateral Borel representation and first Painlevé singularity", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1281, endLine := 1320 } }] }
%%%

*Classical lateral Borel representation and first Painlevé singularity.*

In the normalized Painlevé-I Boutroux variable, the adjacent tritronquée solutions are the lateral Borel sums with zero beyond-all-orders constants. Their zero-instanton Borel transform has local form $`S(1-s)^{-1/2}\alpha(s)+\beta(s)` at $`s=1`, with $`\alpha,\beta` analytic and $`\alpha(1)=1`; analytic continuation and weighted Laplace integrability hold on the required lateral rays. This primitive does not assert the paper’s uniform-in-order jump or coefficient remainder.

*Parameters and scope.* Exactly the objects and parameter domain of the independent external statement above; no extra stable-amplitude hypothesis is introduced. All constants and scope restrictions are retained in the statement. Any missing precise library/source locator is explicitly marked verification-pending. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:ext:painleve-borel"

The external result requires the cited hypotheses and normalization. CCH arXiv1310.5330v2 Theorem2, Proposition3(i), Theorem7/Note8(ii), Lemma17(c),(f); primary HTML was checked. Exact normalization transformation is written at appC1285–1299.

:::

:::proposition "v5:ext:painleve-contour" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.External.PainleveAnalytic.GIKMData.actual_coefficient_contour, WP.External.PainleveAnalytic.exists_gikm_data")
%%%
source := { document := "paper-v5", spans := #[{ page := "139", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Classical exact zero-instanton coefficient contour", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1362, endLine := 1374 } }] }
%%%

*Classical exact zero-instanton coefficient contour.*

For the GIKM normalized adjacent tritronquée solutions and one fixed sufficiently large $`R_0`, $`u_{g,0}=-\frac5{2\pi i}\int_{R_0}^{\infty}t^{5g-2}(u_1(t^2)-u_0(t^2))\,dt+r_g(R_0)` with $`|r_g(R_0)|\le C R_0^{5g}` and $`C` independent of $`g`. This is the finite-radius contour primitive; the uniform Gevrey estimate is a separate paper result.

*Parameters and scope.* Exactly the objects and parameter domain of the independent external statement above; no extra stable-amplitude hypothesis is introduced. All constants and scope restrictions are retained in the statement. Any missing precise library/source locator is explicitly marked verification-pending. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The original register links this external result to the declarations above. Its hypotheses and the proof of each use require separate review. The initial registration recorded the statements before their proofs. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:ext:painleve-contour"

External GIKM arXiv1002.3634v3 Section2.3 equations2.25,2.29,2.30,2.33. Primary source was checked; the order-independent constant is essential.

:::

:::proposition "v5:ext:iz" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.External.itzykson_zuber, WP.External.phiCoefficient, WP.HigherOrder.zeroInstantonCoefficient, WP.HigherOrder.zeroInstantonCoefficient_unique") (uses := "v5:def:intersections")
%%%
source := { document := "paper-v5", spans := #[{ page := "139", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Itzykson–Zuber endpoint identity", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1408, endLine := 1416 } }] }
%%%

*Itzykson–Zuber endpoint identity.*

For $`g\ge2`,

$$`\langle\tau_2^{3g-3}\rangle_g=\frac{2^g(3g-3)!}{(5g-5)(5g-3)}\phi_g,`

 where $`\phi(t)=\sum_{g\ge0}\phi_gt^{(1-5g)/2}`, $`\phi_0=-1`, and $`\phi^{\prime\prime}/3+\phi^2=t`.

*Parameters and scope.* g≥2; specified formal branch phi\_0=−1; conversion phi\_g=−2^g u\_g,0 is paper algebra, not an additional external theorem.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.

*Literature.* Itzykson–Zuber (1992), published equation (6.10); arXiv:hep-th/9201001, Section 6, displayed tau\_2 identity (HTML automatically labels it (6.2)). https://arxiv.org/html/hep-th/9201001 .
:::

:::proof "v5:ext:iz"

Independent external theorem; use only the stated scope and exact literature/library evidence. This report does not prove its actual existence or application. Itzykson–Zuber (1992), published equation (6.10); arXiv:hep-th/9201001, Section 6, displayed tau\_2 identity (HTML automatically labels it (6.2)). https://arxiv.org/html/hep-th/9201001 .

:::

:::proposition "v5:ext:log-gamma-binet" (parent := "external_inputs") (tags := "external-known,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.exact_binet_digamma")
%%%
source := { document := "paper-v5", spans := #[{ page := "141", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Exact Binet and digamma Laplace identities", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1505, endLine := 1511 } }, { citation := "Source convention or proof step — Exact Binet and digamma Laplace identities", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1544, endLine := 1547 } }, { citation := "Source convention or proof step — Exact Binet and digamma Laplace identities", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 1028, endLine := 1033 } }] }
%%%

*Exact Binet and digamma Laplace identities.*

For every real $`x>0`, the exact Binet formula is

$$`\log\Gamma(x)=(x-\tfrac12)\log x-x+\tfrac12\log(2\pi)+\int_0^\infty e^{-xt}\left(\frac1{e^t-1}-\frac1t+\frac12\right)\frac{dt}{t}.`

For the real digamma function $`\psi(x)=\Gamma'(x)/\Gamma(x)`,

$$`\psi(x)=\log x+\int_0^\infty e^{-xt}\left(\frac1t-\frac1{1-e^{-t}}\right)dt.`

Each displayed integrand is kept combined at zero. The integrals converge absolutely. This input supplies exact identities only; analyticity of the removable kernels, Taylor estimates, factorial integration bounds and uniformity in a growing order remain separate paper proof obligations.

*Parameters and scope.* x is any strictly positive real number; the integration variable t runs over (0,infinity).

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The original exact Binet and digamma identities hold with the original combined kernels and their proved integrability.

*Literature.* [NIST Digital Library of Mathematical Functions — Section 5.9(i), equation (5.9.10\_2), validity |ph z|<pi/2; positive-real restriction used here — Primary equation and its validity condition read at dlmf.nist.gov/5.9, lines 241–257.](https://dlmf.nist.gov/5.9.E10_2) [NIST Digital Library of Mathematical Functions — Section 5.9(ii), equation (5.9.13), Re z>0 — Primary equation and Re z>0 condition read at dlmf.nist.gov/5.9, lines 322–336.](https://dlmf.nist.gov/5.9.E13) Whittaker and Watson, A Course of Modern Analysis (1927) — Section 12.31 — DLMF explicitly identifies this source for (5.9.10\_2); the book itself was not independently reread in this check.
:::

:::proof "v5:ext:log-gamma-binet"

Independent classical identities, restricted to positive reals. NIST DLMF equation 5.9.10\_2 is the exact Binet Laplace representation and 5.9.13 is the exact digamma representation, both valid in Re z>0. The source paper derives its own uniform Taylor/Laplace estimates from these formulas.

:::

:::proposition "v5:ext:two-constants" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.Repr2.realSlit, WP.V5.Task2.HigherOrder.Repr2.slitDisk, WP.V5.Task2.HigherOrder.Repr2.SlitDirichletWeight, WP.V5.Task2.HigherOrder.Repr2.exists_slit_dirichlet_weight, WP.V5.Task2.HigherOrder.Repr2.slit_two_constants")
%%%
source := { document := "paper-v5", spans := #[{ page := "143", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Two-constants principle for a slit domain", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 77, endLine := 88 } }] }
%%%

*Two-constants principle for a slit domain.*

For a bounded holomorphic $`f` on a disk slit along a compact real segment, with boundary bounds $`|f|\le b` on the slit and $`|f|\le B` on the outer boundary, $`0<b\le B`, the harmonic-measure bound $`\omega(z)\ge\alpha` implies $`|f(z)|\le b^{\alpha}B^{1-\alpha}`. Boundary regularity or limiting exhaustion must be supplied. The explicit slit lower bounds belong to the paper’s claim:slit-propagation.

*Parameters and scope.* Exactly the objects and parameter domain of the independent external statement above; no extra stable-amplitude hypothesis is introduced. All constants and scope restrictions are retained in the statement. Any missing precise library/source locator is explicitly marked verification-pending. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Lean constructs the continuous Dirichlet weight on the slit disk and proves the two-constants inequality with the original independent bounds at the slit and outer circle. The bibliographic review remains separate.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.
:::

:::proof "v5:ext:two-constants"

Construct continuous functions equal to one on the slit by iterating a double cover. The error on the outer circle tends to zero. The maximum principle gives uniform convergence, and the harmonic limit gives the weight. Apply the subharmonic maximum principle to the logarithm of the modulus with the boundary bounds.

:::

:::proposition "v5:ext:contour-substitution" (parent := "verification_pending") (tags := "verification-pending,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.Repr2.orientedArcIntegral, WP.V5.Task2.HigherOrder.Repr2.finiteContourIntegral, WP.V5.Task2.HigherOrder.Repr2.positiveCircle, WP.V5.Task2.HigherOrder.Repr2.integralWindingIndex, WP.V5.Task2.HigherOrder.Repr2.contour_substitution_complete")
%%%
source := { document := "paper-v5", spans := #[{ page := "149", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Analytic residue substitution and finite contour deformation", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 639, endLine := 644 } }] }
%%%

*Analytic residue substitution and finite contour deformation.*

An analytic local change of variable $`z=Z(u)` with $`Z(0)=0`, $`Z^{\prime}(0)\ne0` preserves the residue integral after multiplication by $`Z^{\prime}(u)`; homotopic finite contour arcs in a common holomorphic domain have equal integrals. Integrability, orientations and the image winding once around zero must be stated.

*Parameters and scope.* Exactly the objects and parameter domain of the independent external statement above; no extra stable-amplitude hypothesis is introduced. All constants and scope restrictions are retained in the statement. Any missing precise library/source locator is explicitly marked verification-pending. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Lean verifies all three clauses for the prescribed oriented arcs, homotopy and winding index, with the original endpoint conditions.

The exact source, application conditions or implementation remains to be verified. This is not an approved external admission.
:::

:::proof "v5:ext:contour-substitution"

Reparametrize the oriented arcs, apply homotopy invariance to their sum and identify the winding index using local primitives.

:::
