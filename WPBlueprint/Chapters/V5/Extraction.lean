import Papers.WP.Proof.AlgebraicGeometry.ActualJointGaussianOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualJointCoefficientRanges
import Papers.WP.Proof.AlgebraicGeometry.ActualJointFiniteModelComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCoefficientControls
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointExpansionLaws
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSharpLeadingTerm
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFourierAndEndpoints
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointAdjacent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointExtractionEstimates
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRatios
import Papers.WP.Proof.Statements
import Papers.WP.MainResult
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointZograf
import Papers.WP.Proof.External.WeilPeterssonGeometry
import Papers.WP.Proof.HigherOrder.Endpoint
import Papers.WP.Proof.HigherOrder.Extraction
import Papers.WP.Proof.HigherOrder.ExtractionIndexRanges
import Papers.WP.Proof.HigherOrder.FiniteSeries
import Papers.WP.Proof.HigherOrder.LocalComparison
import Papers.WP.Proof.HigherOrder.LocalComparisonSource
import Papers.WP.Proof.HigherOrder.PoissonCentralPolynomials
import Papers.WP.Proof.HigherOrder.V5OverlapConclusionsDefinitions
import Papers.WP.Proof.HigherOrder.V5SlitComparisonDefinitions
import Papers.WP.Proof.Statements.AbsoluteVolume
import Papers.WP.Proof.Statements.AdjacentEndpointLimits
import Papers.WP.Proof.Statements.Basic
import Papers.WP.Proof.Statements.Boundary
import Papers.WP.Proof.Statements.Coefficients
import Papers.WP.Proof.Statements.ConvolutionDefinitions
import Papers.WP.Proof.Statements.CuspLocalLimit
import Papers.WP.Proof.Statements.Kernels
import Papers.WP.Proof.Statements.Parameter
import Papers.WP.Proof.Statements.ParameterDefinitions
import Papers.WP.Proof.Statements.PhaseChangeDefinitions
import Papers.WP.Proof.Statements.Poisson
import Papers.WP.Proof.Statements.PoissonDefinitions
import Papers.WP.Proof.Statements.QuantitativeAdjacent
import Papers.WP.Proof.Statements.QuantitativeCuspLocal
import Papers.WP.Proof.Statements.SharpExtraction
import Papers.WP.Proof.Statements.UnmarkedReduction
import Papers.WP.Proof.Statements.V5.HigherOrder.ConsequenceStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.GevreyOneStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.IntermediateStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.NumericalStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.PoissonGevreyFamilyDefinitions
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.PoissonGevreyFamilyStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining2.JointFiniteModelDefinitions
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining2.JointFiniteModelStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining3.GaussianConclusions
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining3.GaussianCoordinateStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining3.GaussianDefinitions
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining3.JointGaussianOverlapStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining3.SourceModelCertificate
import Papers.WP.Proof.Statements.V5.HigherOrder.Repr.PhaseConstructionStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Repr2.CriticalFourierStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Repr2.PoissonCentralTailStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Repr2.SlitComparisonStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Repr3.JointCutoffPoleStatements
import Papers.WP.Proof.Statements.VolumeRatios
import Papers.WP.Proof.Statements.Volumes
import Papers.WP.Proof.Statements.ZografConstant
import Papers.WP.Proof.Volumes.MarkedFourierBounds
import Papers.WP.Proof.Volumes.PlanarInverse
import Verso
import VersoManual
import VersoBlueprint

/-! Generated v5 mathematical Blueprint chapter; see audit/v5/targets.json. -/

open Verso.Genre Verso.Genre.Manual Informal

set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.style.emptyLine false

#doc (Manual) "v5: Coefficient extraction and absolute volumes" =>

# v5: Coefficient extraction and absolute volumes

Source: paper v5. Informal statements and proof outlines below do not constitute checked Lean proofs.

:::definition "v5:eq:intro-Phi" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.Phi, WP.volumeModel, WP.inverseY") (uses := "v5:def:bessel, v5:def:wp-volume")
%%%
source := { document := "paper-v5", spans := #[{ page := "5", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:intro-Phi", citation := "1.1 — Normalized cusp generating functions", text := some { path := "source/arxiv-v5/01a-volume-results.tex", startLine := 4, endLine := 14 } }] }
%%%

*1.1 — Normalized cusp generating functions.*

For every genus $`g\in\mathbb N`, define the normalized cusp generating function by $`\Phi_g(x)=\sum_{n\ge0}V_{g,n}x^n/((2\pi^2)^{3g-3+n}n!)`, omitting the unstable terms $`2g-2+n\le0`. The inverse cusp coordinate $`Y(x)` is the inverse of $`X` on $`[0,y_0]`. The separate genus-zero identity $`\Phi_0^{\prime\prime}=Y` is a theorem, with a local proof in the planar-weight summability result.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.

Background links: {bpref "v5:claim:planar-weight-summability"}[v5:claim:planar-weight-summability].
:::

:::proof "v5:eq:intro-Phi"

Definition; the genus-zero inverse identity is a separate classical input and is not proved by defining the series.

:::

:::definition "v5:eq:SP1" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.T, WP.stationaryIntegral, WP.r, WP.stationary_root") (uses := "v5:def:bessel, v5:eq:P1")
%%%
source := { document := "paper-v5", spans := #[{ page := "5", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:SP1", citation := "1.2 — Stationary parameter from the first kernel zero", text := some { path := "source/arxiv-v5/01a-volume-results.tex", startLine := 16, endLine := 24 } }] }
%%%

*1.2 — Stationary parameter from the first kernel zero.*

For $`0\le Y<y_0`, let $`r(Y)` be the first positive zero of the actual kernel $`K_Y`, and put $`\Delta(Y)=r(Y)/2`, $`T(Y)=Y+\Delta(Y)`. The equivalent stationary equation is

$$`\int_Y^{T(Y)}\frac{X'(v)}{\sqrt{T(Y)-v}}\,\mathrm dv=0.`

The range $`T(Y)\in(y_0,\pi^2/4]`, uniqueness in that range, analytic branch and endpoint/derivative assertions are proved separately in the stationary-root subclaim and parameter lemma. They are not assumed by this definition.

*Parameters and scope.* Y∈\[0,y0); r>0; Delta=r/2; T=Y+Delta.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:eq:SP1" (uses := "v5:eq:P1, v5:eq:P5")

The positive simple-root description supplies r. Substitute v=T−Delta s² in the actual K integral, obtaining the displayed integral as 2sqrt(Delta)K\_Y(2Delta)=0. Use no density bijection or later volume result.

:::

:::definition "v5:eq:SP2" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.Delta, WP.action, WP.density") (uses := "v5:def:bessel, v5:eq:SP1")
%%%
source := { document := "paper-v5", spans := #[{ page := "5", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:SP2", citation := "1.3 — Action and cusp-density normalization", text := some { path := "source/arxiv-v5/01a-volume-results.tex", startLine := 25, endLine := 31 } }] }
%%%

*1.3 — Action and cusp-density normalization.*

For the actual stationary parameter $`T(Y)` and $`\Delta(Y)=T(Y)-Y`, define on $`0\le Y<y_0`

$$`I(Y)=\int_Y^{T(Y)}X'(v)\sqrt{T(Y)-v}\,\mathrm dv,\qquad \lambda(Y)=\frac{2X(Y)\sqrt{\Delta(Y)}}{I(Y)}.`

Positivity of $`I` and strict analytic bijectivity of $`\lambda` are separate proved assertions of the parameter lemma, rather than fields postulated by these formulas.

*Parameters and scope.* Every Y∈\[0,y0); the actual root T and action I; no free substitute functions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:eq:SP2"

Introduce precisely the two displayed functions from the actual root. Action positivity and all density properties remain independent obligations proved by the source parameter analysis.

:::

:::definition "v5:def:leading-volume" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.leadingVolume, WP.varpi, WP.densityY") (uses := "v5:eq:intro-Phi, v5:lem:parameter")
%%%
source := { document := "paper-v5", spans := #[{ page := "7", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Explicit absolute-volume leading model", text := some { path := "source/arxiv-v5/01a-volume-results.tex", startLine := 66, endLine := 86 } }] }
%%%

*Explicit absolute-volume leading model.*

For $`g\ge2,n\ge1`, put $`h=2g-1`, $`k=n-1`, choose $`Y\in[0,y_0)` by $`\lambda(Y)=2k/h` and set $`x=X(Y)`. Define $`\widehat V_{g,n}=(2\pi^2)^{3g-3+n}\Gamma(h)\varpi(Y)(\sqrt2I(Y))^{-h}(k/(\mathrm e x))^k\sqrt{k/(hx\Psi^{\prime}(x))}/(\pi4^g\sqrt{\pi h})`, where $`\Psi(X(Y))=\lambda(Y)/2`. The positive function $`\varpi` is determined by $`\varpi(Y)^2=I(Y)\Delta(Y)^{-3/2}/\int_0^1(1-s^2)X(T-\Delta s^2)/(T-\Delta s^2)\,ds`. Interpret $`X(v)/v` by its entire continuation with value1 at0. At $`k=0`, both k-dependent factors have value1 and $`Y=0,\varpi(0)=1`. For $`n=0`, define $`\widehat V_{g,0}=\Gamma(2g-2)(4\pi^2)^{2g-3}/\sqrt{\pi g}`.

*Parameters and scope.* g≥2; n≥1; h=2g−1, k=n−1, λ(Y)=2k/h and x=X(Y). At k=0 both k factors equal one. For n=0 the separate Gamma expression applies. varpi is positive, X(v)/v is continued as 1 at v=0. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:def:leading-volume"

Define the saddle Y by λ(Y)=2(n−1)/(2g−1), use the positive square root for varpi and continuous k=0 values. Section 11 proves equivalence to the marked model.

:::

:::theorem "v5:thm:intro-absolute" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.absolute_expansion, WP.actual_theorem_one_one, WP.actual_theorem_one_one_linear_floor") (uses := "v5:def:absolute-correction-coefficients, v5:def:leading-volume")
%%%
source := { document := "paper-v5", spans := #[{ page := "8", pdf := some { path := "source/paper-v5.pdf" }, anchor := "thm:intro-absolute", citation := "1.1 — Uniform absolute expansion", text := some { path := "source/arxiv-v5/01a-volume-results.tex", startLine := 90, endLine := 102 } }] }
%%%

*1.1 — Uniform absolute expansion.*

There are constants $`C,B,c,g_0>0` such that, for every $`g\ge g_0` and every integer $`0\le K\le c(2g-1)`,
$$`\sup_{n\ge0}\left|\frac{V_{g,n}}{\widehat V_{g,n}}
       -\sum_{j=0}^K\frac{A_j(g,n)}{(2g-1)^j}\right|
 \le\frac{CB^{K+1}(K+1)!}{(2g-1)^{K+1}},`
and the coefficients satisfy $`|A_j(g,n)|\le CB^jj!` for all $`g\ge g_0` and $`n\ge0`. In particular,
$$`\sup_{n\ge0}\left|\frac{V_{g,n}}{\widehat V_{g,n}}-1\right|=O(g^{-1}).`
Taking $`K` to be a sufficiently small fixed multiple of $`g`, rounded down to an integer, gives relative error $`O(\mathrm{e}^{-ag})` for some $`a>0`, uniformly in $`n`.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The Task 2 theorem `WP.V5.Task2.HigherOrder.absolute_expansion` takes an intersection theory `P` and a WP geometry `G` for that theory. `WP.actual_theorem_one_one` uses `jointTheory` and `jointGeometry` for all $`n\ge 0`. Its exponential estimate uses $`K=\lfloor c^{\prime}(2g-1)\rfloor` for some $`0<c^{\prime}\le c`. For the cutoff $`K=\lfloor tg\rfloor` in the final sentence, `WP.actual_theorem_one_one_linear_floor` gives a common prefactor and genus threshold for all $`0<t\le\delta`, with $`\delta>0`. The rate $`a=t\log 2` is positive for each fixed $`t` and independent of $`n`.
:::

:::proof "v5:thm:intro-absolute" (uses := "v5:aux:optimal-truncation, v5:claim:gevrey-remainders, v5:claim:leading-model-identification, v5:eq:AV6, v5:eq:TL50, v5:thm:canonical-expansion")

Apply canonical extraction for n≥1; derive n=0 via exact dilaton and summable one-marking scalar hierarchy; finite product preserves a common Gevrey constant, then optimize truncation. For the genus cutoff, take $`\delta=\min(c,1/(4B))` and increase the genus threshold so that $`g\ge 4B`. Then $`K\le c(2g-1)` and $`L=K+1>tg` satisfies $`BL/(2g-1)\le 1/2`. Using $`L!\le L^L` bounds the error by $`C2^{-L}\le C\exp(-tg\log 2)`.

:::

:::corollary "v5:cor:constant" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.zograf_constant, WP.actual_corollary_one_two") (uses := "v5:eq:intro-Phi")
%%%
source := { document := "paper-v5", spans := #[{ page := "8", pdf := some { path := "source/paper-v5.pdf" }, anchor := "cor:constant", citation := "1.2 — Zograf's constant", text := some { path := "source/arxiv-v5/01a-volume-results.tex", startLine := 110, endLine := 116 } }] }
%%%

*1.2 — Zograf's constant.*

For every fixed $`n\ge0`, as $`g\to\infty`,
$$`V_{g,n}=\frac{(2g-3+n)!\,(4\pi^2)^{2g-3+n}}{\sqrt{\pi g}}
 \bigl(1+O_n(g^{-1})\bigr).`

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* For every fixed nonnegative cusp count, `WP.actual_corollary_one_two` specializes `WP.zograf_constant` to `jointTheory` and identifies its volume with `measuredCusp` via `jointGeometry` on stable pairs. The genus threshold is raised to at least two to ensure stability. The comparison with the one-marking prefactor uses the universal leading term. Internally, `External.fixed_cusps_universal_leading` takes the constant one using the independent first-order numerical estimate from `intro_absolute_numerical_assembly`.
:::

:::proof "v5:cor:constant" (uses := "v5:ext:fixed-cusps, v5:prop:prefactor")

Determine the fixed one-marking normalization from the endpoint, then compare with the universal constant in MZ Theorem1.2. No all-order theorem is needed.

:::

:::definition "v5:def:volume-ratios" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.profileB, WP.profileC, WP.densityY, WP.parameter_regular") (uses := "v5:eq:TL32, v5:lem:parameter")
%%%
source := { document := "paper-v5", spans := #[{ page := "9", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Volume ratios and density profiles", text := some { path := "source/arxiv-v5/01a-volume-results.tex", startLine := 125, endLine := 138 } }] }
%%%

*Volume ratios and density profiles.*

For sufficiently large natural $`g`, set $`B_{g,n}=V_{g,n}/V_{g-1,n+2}` and $`C_{g,n}=V_{g,n+1}/(2gV_{g,n})` for $`n\ge0`, and $`D_{g,n}=V_{g,n}^2/(V_{g,n-1}V_{g,n+1})` for $`n\ge1`. Using the parameter bijection, define $`\mathcal B(\lambda(Y))=\pi^2/(4\Delta(Y))` and $`\mathcal C(\lambda(Y))=\lambda(Y)\pi^2/X(Y)`, with continuous values $`\mathcal B(0)=1` and $`\mathcal C(0)=4\pi^2`.

*Parameters and scope.* For sufficiently large natural g: B and C are defined for n≥0, D for n≥1. Profiles are functions of λ≥0 defined through the bijection λ(Y), with continuous endpoint values. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:def:volume-ratios"

Definitions; existence of the inverse density coordinate is Lemma 3.1.

:::

:::definition "v5:eq:SP3" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.profileBParameter, WP.V5.Task2.HigherOrder.profileCParameter, WP.V5.Task2.HigherOrder.parameter_profile_zero_values") (uses := "v5:eq:SP1, v5:eq:SP2")
%%%
source := { document := "paper-v5", spans := #[{ page := "9", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:SP3", citation := "1.7 — Parametric volume-ratio profile formulas", text := some { path := "source/arxiv-v5/01a-volume-results.tex", startLine := 133, endLine := 138 } }] }
%%%

*1.7 — Parametric volume-ratio profile formulas.*

The parameter formulas specifying the volume-ratio profiles are, for $`0<Y<y_0`,

$$`b(Y)=\frac{\pi^2}{4\Delta(Y)},\qquad c(Y)=\frac{\lambda(Y)\pi^2}{X(Y)}.`

Their continuous zero-parameter values are $`b(0)=1` and $`c(0)=4\pi^2`. These are the right-hand sides in the paper's notation $`\mathcal B(\lambda(Y))=b(Y)` and $`\mathcal C(\lambda(Y))=c(Y)`. Reading these parameter functions as single-valued functions of every density is the subsequent reparametrization justified by the parameter bijection and recorded in the separate volume-ratio definition.

*Parameters and scope.* 0<Y<y0 for the quotient expressions; at Y=0 use the proved continuous extensions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:eq:SP3" (uses := "v5:claim:stationary-root-branch, v5:def:bessel, v5:eq:SP9")

The formulas themselves specify parameter profiles. T(0)=pi²/4 and the independently computed lambda(Y)=4Y+O(Y²), X(Y)=Y+O(Y²) give the stated zero extensions. Lemma parameter is used only later to transport these profiles to the density variable; it is not a prerequisite of this parametrized component.

:::

:::theorem "v5:thm:volume" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.volume_ratios_complete, WP.actual_theorem_one_three") (uses := "v5:def:volume-ratios")
%%%
source := { document := "paper-v5", spans := #[{ page := "9", pdf := some { path := "source/paper-v5.pdf" }, anchor := "thm:volume", citation := "1.3 — Uniform volume ratios", text := some { path := "source/arxiv-v5/01a-volume-results.tex", startLine := 142, endLine := 158 } }] }
%%%

*1.3 — Uniform volume ratios.*

There are constants $`C_0,g_0>0` such that, for every $`g\ge g_0`,
$$`\sup_{n\ge0}\left|\frac{B_{g,n}}{\mathcal B(n/g)}-1\right|\le\frac{C_0}{g},
 \qquad
 \sup_{n\ge0}\left|\frac{C_{g,n}}{\mathcal C(n/g)}-1\right|\le\frac{C_0}{g},`
and
$$`\sup_{n\ge1}|D_{g,n}-1|\le\frac{C_0}{g}.`
In particular, along every path $`n/g\to\infty` with $`g\to\infty`,
$$`B_{g,n}\sim\frac{\pi^2}{3\sqrt5\,j_{0,1}}\sqrt{n/g},\qquad
 C_{g,n}\sim\frac{\pi^2}{x_c}\frac ng.`

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* `WP.actual_theorem_one_three` gives the three bounds for the measured cusp volumes with one threshold and one constant. The two high-density equivalents use the first positive Bessel zero and the critical parameter along every path in the stated range.
:::

:::proof "v5:thm:volume" (uses := "v5:claim:volume-ratio-limits, v5:claim:volume-ratio-rate, v5:lem:parameter")

Keep the two proofs separate: Section9 gives o(1) from the leading local limit, Section11 gives O(1/g) from fixed-order sharp extraction and saddle displacement; endpoint parameter expansions give high-density equivalents.

:::

:::definition "v5:def:one-boundary-coefficients" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.boundaryA, WP.bracketB, WP.External.wpVolume") (uses := "v5:def:wp-brackets")
%%%
source := { document := "paper-v5", spans := #[{ page := "10", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — One-boundary coefficients and bracket normalization", text := some { path := "source/arxiv-v5/01a-volume-results.tex", startLine := 164, endLine := 170 } }] }
%%%

*One-boundary coefficients and bracket normalization.*

For $`g\ge1` and $`N=3g-2`, define $`a_{g,k}` by $`V_{g,1}(L)=\sum_{k=0}^N a_{g,k}L^{2k}/(2k+1)!`. The corresponding bracket coefficient in $`V_{g,1}(2L)` is $`b_{g,k}=[\tau_k]_{g,1}=4^k a_{g,k}`. Thus adjacent bracket and polynomial coefficient ratios differ by the factor4.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:def:one-boundary-coefficients"

Coefficient definition and change L↦2L give b\_g,k=4^k a\_g,k.

:::

:::theorem "v5:thm:coefficient" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.trig_saddle_spec, WP.quantitative_adjacent, WP.adjacent_endpoint_limits, WP.actual_one_boundary_volume, WP.actual_quantitative_adjacent, WP.actual_adjacent_endpoint_limits") (uses := "v5:def:one-boundary-coefficients")
%%%
source := { document := "paper-v5", spans := #[{ page := "10", pdf := some { path := "source/paper-v5.pdf" }, anchor := "thm:coefficient", citation := "1.4 — All adjacent degrees", text := some { path := "source/arxiv-v5/01a-volume-results.tex", startLine := 174, endLine := 192 } }] }
%%%

*1.4 — All adjacent degrees.*

For $`0\le k<N`, let $`t_{g,k}\in(0,\pi)` be determined by
$$`\frac{2k+1}{2g-1}
 =\frac{t_{g,k}^{2}\sin t_{g,k}}
 {\sin t_{g,k}-t_{g,k}\cos t_{g,k}}.`
Then
$$`\sup_{0\le k<3g-2}
 \left|\frac{a_{g,k}/a_{g,k+1}}{4\pi^2/t_{g,k}^{2}}-1\right|
 =O(g^{-1/8}).`
In particular, $`a_{g,k}/a_{g,k+1}\to4` for every $`k=o(g)`, and, with $`m=N-k\ge1`,
$$`\frac{a_{g,N-m}}{a_{g,N-m+1}}
 \sim\frac{4\pi^2g}{5m}\qquad\text{if }m=o(g).`

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The actual one-boundary volume supplies the coefficients. Both quantitative rates and both sublinear endpoint limits use that family.
:::

:::proof "v5:thm:coefficient" (uses := "v5:eq:C2, v5:thm:quantitative-coefficient")

Use the harmonic-model coefficient saddle comparison and the independent quantitative three-range estimate in Appendix F.

:::

:::lemma_ "v5:lem:convolution" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.positive_convolution, WP.universalV, WP.convolutionR, WP.actual_positive_convolution") (uses := "v5:eq:intro-Phi")
%%%
source := { document := "paper-v5", spans := #[{ page := "44", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:convolution", citation := "9.1 — Positive convolution factor", text := some { path := "source/arxiv-v5/09-extraction.tex", startLine := 20, endLine := 29 } }] }
%%%

*9.1 — Positive convolution factor.*

For each stable marked pair $`(g,p)` with $`p\ge1`, the marked generating
function has the exact factorization
$$`\Phi_g^{(p)}(x)=V(x)^h R_{g,p}(x),\qquad
 V(x)=Y'(x)=1/a(Y(x)),\qquad h=2g-2+p,` where $`R_{g,p}` has nonnegative Taylor coefficients and
converges for $`0\le x<x_c`.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The factorization holds for each stable positively marked pair, with the original complexity exponent. The nonnegative residual Taylor series converges throughout the open disk. The inverse branch derivative equals the reciprocal of a.
:::

:::proof "v5:lem:convolution" (uses := "v5:claim:amplitude-kernel-homogeneity, v5:claim:inverse-cusp-positivity, v5:eq:H8, v5:lem:kernel-positivity")

Undo H9 normalization: each amplitude is a nonnegative polynomial homogeneous of total kernel degree h and weighted degree m. Remove a^-h. Prove Y has nonnegative coefficients by Bessel zero positivity, Hadamard product and Lagrange inversion; establish radius xc via Pringsheim and the quadratic singularity. Compose with the positive kernel series and use H8.

:::

:::proposition "v5:claim:amplitude-kernel-homogeneity" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.amplitude_kernel_homogeneity, WP.V5.Task2.HigherOrder.actual_amplitude_kernel_homogeneity")
%%%
source := { document := "paper-v5", spans := #[{ page := "44", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Positive total and weighted homogeneity of unrescaled amplitudes", text := some { path := "source/arxiv-v5/09-extraction.tex", startLine := 48, endLine := 54 } }] }
%%%

*Positive total and weighted homogeneity of unrescaled amplitudes.*

For every stable marked pair $`(g,p)`, the unrescaled shifted amplitude is a finite polynomial with nonnegative coefficients in the independent kernel variables $`\vartheta_\ell=[z^\ell]K_Y(z)^{-1}`. Every monomial has total degree $`h=2g-2+p` and weighted degree $`m=3g-3+p-|\mathbf d|`, where $`\vartheta_\ell` has weight $`\ell`. The bases are $`U_{0,3}=\vartheta_0`, $`U_{1,1}(1)=\vartheta_0/8` and $`U_{1,1}(0)=\vartheta_1/8`. Consequently removing $`a^{-1}` from every kernel factor removes exactly $`a^{-h}`.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The kernel polynomial for the realized theory has both prescribed degrees and the three initial values. Scaling every kernel input by a common factor raises it to exactly the complexity power.
:::

:::proof "v5:claim:amplitude-kernel-homogeneity" (uses := "v5:eq:H9")

Induct on stable complexity from the three listed bases. Linear branches add one kernel factor; split child complexities sum to h−1.

:::

:::proposition "v5:claim:inverse-cusp-positivity" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.inverse_cusp_positivity, WP.V5.Task2.HigherOrder.actual_inverse_cusp_positivity") (uses := "v5:def:bessel")
%%%
source := { document := "paper-v5", spans := #[{ page := "44", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Positive inverse cusp series with exact critical radius", text := some { path := "source/arxiv-v5/09-extraction.tex", startLine := 56, endLine := 76 } }] }
%%%

*Positive inverse cusp series with exact critical radius.*

The local inverse $`Y(x)` of the explicit Bessel function $`X` satisfies $`Y(0)=0` and $`[x^k]Y(x)>0` for all integers $`k\ge1`. Its radius of convergence is exactly $`x_c=X(y_0)`. All nonzero zeros $`\beta_j` of $`X` are positive real, and $`X(y)=y\prod_j(1-y/\beta_j)`; Lagrange inversion gives $`[x^k]Y(x)=k^{-1}[y^{k-1}](y/X(y))^k`. Composition with the nonnegative kernel Taylor series converges for $`0\le x<x_c`.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The realized planar inverse vanishes at zero and has nonnegative Taylor coefficients. The coefficient and analytic identities hold throughout the open critical disk.
:::

:::proof "v5:claim:inverse-cusp-positivity" (uses := "v5:ext:hadamard-order-half, v5:ext:lagrange-inversion, v5:ext:pringsheim, v5:lem:kernel-zeros")

Energy identity forces every nonzero zero of X to be positive real. Order one half Hadamard factorization then makes the Lagrange coefficients positive. Pringsheim excludes smaller radius, while quadratic criticality forces radius at most xc.

:::

:::proposition "v5:eq:TL35" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.marked_generating_circle_domination, WP.PositiveConvolution.planarThird_ofReal, WP.actual_marked_generating_circle_domination, WP.PositiveConvolution.actual_planarThird_ofReal")
%%%
source := { document := "paper-v5", spans := #[{ page := "45", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL35", citation := "9.2 — Characteristic-function domination from the positive factor", text := some { path := "source/arxiv-v5/09-extraction.tex", startLine := 82, endLine := 89 } }] }
%%%

*9.2 — Characteristic-function domination from the positive factor.*

For every stable $`(g,p)` with $`p\ge1`, $`h=2g-2+p`, $`x\in(0,x_c)` and real $`\theta`, $`|\Phi_g^{(p)}(x\mathrm e^{i\theta})/\Phi_g^{(p)}(x)|\le|V(x\mathrm e^{i\theta})/V(x)|^h`, where $`V=Y^{\prime}=1/(a\circ Y)`.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The full generating function on the circle is dominated by the planar ratio to the complexity power. The third planar derivative agrees with the positive real reciprocal along the real branch.
:::

:::proof "v5:eq:TL35" (uses := "v5:lem:convolution")

Triangle inequality for the nonnegative R coefficients, followed by cancellation of R(x).

:::

:::proposition "v5:eq:TL36" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.coefficient_law_endpoint_scales, WP.V5.Task2.HigherOrder.actual_coefficient_law_endpoint_scales")
%%%
source := { document := "paper-v5", spans := #[{ page := "45", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL36", citation := "9.3 — Endpoint scales for the positive factor and model cumulants", text := some { path := "source/arxiv-v5/09-extraction.tex", startLine := 97, endLine := 112 } }] }
%%%

*9.3 — Endpoint scales for the positive factor and model cumulants.*

As $`x\downarrow0`, $`V(x)=1+x+O(x^2)` and $`\Psi(x)=\mathscr D\Psi(x)=\mathscr D^2\Psi(x)=2x+O(x^2)`, where each equality denotes its own expansion. As $`x\uparrow x_c`, with $`\varepsilon=1-x/x_c`, $`\Psi(x)=5(1+O(\sqrt\varepsilon))/(4\varepsilon)`, $`\mathscr D\Psi(x)=5(1+O(\sqrt\varepsilon))/(4\varepsilon^2)` and $`\mathscr D^2\Psi(x)=O(\varepsilon^{-3})`. On every compact subinterval of $`(0,x_c)` the needed derivatives are bounded and $`\mathscr D\Psi` is bounded away from zero.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The estimates at zero extend through the second Euler derivative. At the critical endpoint the leading coefficient is five fourths. All Euler derivatives are bounded on compact interior intervals, where the variance is bounded below.
:::

:::proof "v5:eq:TL36" (uses := "v5:lem:parameter")

Combine parameter lemma endpoint expansions with a(Y)=1−Y+O(Y²), Y(x)=x+O(x²); interior bounds use positivity and compactness.

:::

:::definition "v5:def:coefficient-probability-model" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.cuspMass, WP.Psi, WP.euler") (uses := "v5:def:cusp-euler-density, v5:eq:TL32, v5:eq:intro-Phi")
%%%
source := { document := "paper-v5", spans := #[{ page := "45", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Coefficient law, model center and variance", text := some { path := "source/arxiv-v5/09-extraction.tex", startLine := 114, endLine := 120 } }] }
%%%

*Coefficient law, model center and variance.*

For fixed $`p\ge1`, stable $`(g,p)`, $`h=2g-2+p` and $`x\in(0,x_c)`, let $`F=\Phi_g^{(p)}`. Define $`\mathbb P_x(N=k)=[z^k]F(z)x^k/F(x)` for every integer $`k\ge0`, and $`\mu=h\Psi(x)`, $`\sigma^2=h\mathscr D\Psi(x)`. These are a model center and model variance; equality to the exact finite-genus mean or variance is not asserted.

*Parameters and scope.* Fixed p≥1; stable (g,p), h=2g−2+p; x∈(0,xc); integer k≥0. mu=hPsi(x), sigma²=h D Psi(x)>0. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:def:coefficient-probability-model"

Nonnegative coefficients and convergence normalize the point masses. mu and sigma are model scales, not asserted to equal finite-genus moments.

:::

:::proposition "v5:claim:central-limit" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.coefficient_central_limit, WP.V5.Task2.HigherOrder.actual_coefficient_central_limit") (uses := "v5:def:coefficient-probability-model")
%%%
source := { document := "paper-v5", spans := #[{ page := "45", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Gaussian central limit along all diverging model means", text := some { path := "source/arxiv-v5/09-extraction.tex", startLine := 120, endLine := 145 } }] }
%%%

*Gaussian central limit along all diverging model means.*

Fix $`p\ge1`. Along every sequence of stable states and $`x\in(0,x_c)` with $`h\to\infty` and $`\mu=h\Psi(x)\to\infty`, the coefficient-law variable satisfies $`(N-\mu)/\sigma\Longrightarrow\mathcal N(0,1)`. For each fixed real $`u`, its log moment generating function is the integral $`\int_0^{u/\sigma}\{h\Psi(x\mathrm e^s)-h\Psi(x)+O_p(\Psi(x\mathrm e^s))\}\,ds`, which tends to $`u^2/2`. No relation to the distance from $`x` to either endpoint is imposed.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The centered log moment generating function converges to the quadratic exponent for every real argument, and the distribution functions converge to the Gaussian law as both h and the mean diverge.
:::

:::proof "v5:claim:central-limit" (uses := "v5:eq:TL30, v5:eq:TL36, v5:ext:mgf-continuity")

Integrate TL30 over real logarithmic tilts, control Taylor and integrated errors separately in the three cusp-weight regimes, then use tightness and mgf identification. No derivative of the finite-genus error is taken.

:::

:::proposition "v5:prop:local-limit" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.cusp_local_limit, WP.actual_cusp_local_limit") (uses := "v5:def:coefficient-probability-model")
%%%
source := { document := "paper-v5", spans := #[{ page := "46", pdf := some { path := "source/paper-v5.pdf" }, anchor := "prop:local-limit", citation := "9.2 — Uniform local limit theorem", text := some { path := "source/arxiv-v5/09-extraction.tex", startLine := 161, endLine := 170 } }] }
%%%

*9.2 — Uniform local limit theorem.*

Fix $`p\ge1` and use the notation Equation 9.4. Along every sequence
with $`h\to\infty`, $`\mu\to\infty` and $`x\in(0,x_c)`,
$$`\mathbb P_x(N=k)=\frac{1+o(1)}{\sqrt{2\pi}\sigma}
 \mathrm{e}^{-u^2/2}\qquad\text{whenever }(k-\mu)/\sigma\longrightarrow u.`
No relation between $`h` and the distance from $`x` to $`x_c` is required.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The rescaled probability converges for every sequence with divergent complexity and mean and a convergent standardized index. No separation rate from the critical point occurs.
:::

:::proof "v5:prop:local-limit" (uses := "v5:claim:central-limit, v5:claim:critical-fourier-bounds, v5:ext:fourier")

Apply Fourier inversion to the standardized characteristic functions. The central limit gives pointwise convergence; the three-regime domination provides an integrable majorant with a uniformly negligible outer arc. A subsequence argument covers arbitrary x approaches.

:::

:::proposition "v5:claim:critical-fourier-bounds" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.Repr2.planarCircleRatio, WP.V5.Task2.HigherOrder.Repr2.markedCircleRatio, WP.V5.Task2.HigherOrder.Repr2.critical_fourier_complete, WP.V5.Task2.HigherOrder.Repr2.actual_critical_fourier_complete")
%%%
source := { document := "paper-v5", spans := #[{ page := "46", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Uniform small, interior and critical Fourier domination", text := some { path := "source/arxiv-v5/09-extraction.tex", startLine := 179, endLine := 252 } }] }
%%%

*Uniform small, interior and critical Fourier domination.*

There are fixed $`\delta,\varepsilon_0>0` such that, with $`\varepsilon=1-x/x_c`, $`|V(x\mathrm e^{i\theta})/V(x)|\le(1+\theta^2/(4\varepsilon^2))^{-1/8}` for $`|\theta|\le\delta` and $`0<\varepsilon\le\varepsilon_0`, and $`|V(x\mathrm e^{i\theta})/V(x)|\le C_\delta\sqrt\varepsilon` for $`\delta\le|\theta|\le\pi`. For $`h\ge16`, the critical rescaling $`\theta=\varepsilon t/\sqrt h` gives $`(1+t^2/(4h))^{-h/8}\le(1+t^2/64)^{-2}`; the remaining outer integral is at most $`2\pi\sqrt h C_\delta^h\varepsilon^{h/2-1}` and tends to0 uniformly for arbitrarily small positive $`\varepsilon`. Away from the critical endpoint, the full characteristic function is bounded by $`\exp(-ch\theta^2)` on interior compact sets and $`\exp(-chx\theta^2)` near0.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The estimates cover compact interior intervals, a neighborhood of zero and the critical window. The outer-arc estimate tends to zero uniformly for arbitrarily small positive distances to criticality. The common integrable bound starts at complexity sixteen.
:::

:::proof "v5:claim:critical-fourier-bounds" (uses := "v5:claim:inverse-cusp-positivity, v5:eq:TL35, v5:lem:kernel-zeros, v5:lem:parameter")

For small/interior weights retain masses at zero and one. At criticality factor V=A0(1−z/xc)^−1/2 Xi(sqrt(1−z/xc)); absorb the analytic factor on the small arc and use strict triangle inequality for Y on the closed disk for the outer arc. Rescale θ=εt/sqrt(h) and use h≥16.

:::

:::proposition "v5:eq:TL40" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.retained_mass_fourier, WP.V5.Task2.HigherOrder.retained_mass_sizes, WP.V5.Task2.HigherOrder.actual_retained_mass_sizes") (uses := "v5:lem:convolution")
%%%
source := { document := "paper-v5", spans := #[{ page := "46", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL40", citation := "9.8 — Fourier modulus bound retaining masses at zero and one", text := some { path := "source/arxiv-v5/09-extraction.tex", startLine := 179, endLine := 184 } }] }
%%%

*9.8 — Fourier modulus bound retaining masses at zero and one.*

Let $`p_j\ge0`, $`\sum_{j\ge0}p_j=1`, be the coefficient probabilities of the law with PGF $`V(xz)/V(x)`, where $`V=Y'` and $`0<x<x_c`. Then for every real $`\theta`,

$$`\left|\sum_{j\ge0}p_j\mathrm e^{ij\theta}\right|^2\le1-2p_0p_1(1-\cos\theta).`

On an interior compact interval the two retained masses have uniform positive lower bounds; near zero they satisfy $`p_0\asymp1`, $`p_1\asymp x`. These separate mass estimates are used with this exact elementary inequality.

*Parameters and scope.* Every theta∈R; every physical x∈(0,xc); the probability sequence is normalized and nonnegative.

*Formalization boundary.* The two retained masses have the compact and small-parameter lower bounds. The Fourier inequality holds for any nonnegative unit-mass sequence at every real angle.
:::

:::proof "v5:eq:TL40" (uses := "v5:claim:inverse-cusp-positivity")

Absolute convergence permits expanding the squared modulus. Since 1−cos((j−k)theta)≥0, discard every off-diagonal defect except the pair (j,k)=(0,1). This yields exactly the displayed inequality; compact/interior and small-x mass estimates then give their respective Gaussian bounds without any critical-arc theorem.

:::

:::lemma_ "v5:lem:point-mass" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.point_mass_bound, WP.actual_point_mass_bound") (uses := "v5:eq:TL36")
%%%
source := { document := "paper-v5", spans := #[{ page := "47", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:point-mass", citation := "9.3 — Uniform point-mass bound", text := some { path := "source/arxiv-v5/09-extraction.tex", startLine := 262, endLine := 271 } }] }
%%%

*9.3 — Uniform point-mass bound.*

For every $`c_0>0` there is a constant $`C` with the following property.
Let $`x\in(0,x_c)`, let $`h,h'` be positive integers with $`h'\ge\max(16,c_0h)`,
and let $`G(z)=V(z)^{h'}R(z)`, where $`R` has nonnegative Taylor
coefficients, converges for $`|z|<x_c` and satisfies $`R(x)>0`. Then,
with $`\sigma^2=h\mathscr D\Psi(x)`,
$$`\sup_{j\ge0}\frac{[z^j]G(z)\,x^j}{G(x)}\le\frac C\sigma.`

*Parameters and scope.* For every c0>0 there is C=C(c0). All x∈(0,xc), positive integers h,hprime with hprime≥max(16,c0 h), and arbitrary R with nonnegative Taylor coefficients converging on |z|<xc and R(x)>0 are allowed. G=V^hprime R; sup over every j≥0. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The pointwise bound is simultaneous in every coefficient index. The hypotheses on the complex sum state the convergence and nonnegative real Taylor coefficients of the source. The constant depends on the lower power ratio alone.
:::

:::proof "v5:lem:point-mass" (uses := "v5:claim:critical-fourier-bounds, v5:ext:fourier")

Bound each point mass by the integral of |V(x exp(iθ))/V(x)|^hprime, then reuse the small/interior Gaussian and critical power bounds. The constant depends on c0, never h,hprime,x,j or R.

:::

:::proposition "v5:claim:volume-ratio-limits" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.volume_ratio_limits, WP.actual_theorem_one_three") (uses := "v5:def:volume-ratios")
%%%
source := { document := "paper-v5", spans := #[{ page := "47", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Uniform leading volume-ratio limits without inverse-genus rates", text := some { path := "source/arxiv-v5/09-extraction.tex", startLine := 294, endLine := 379 } }] }
%%%

*Uniform leading volume-ratio limits without inverse-genus rates.*

For the actual WP volumes, as $`g\to\infty`, $`\sup_{n\ge0}|B_{g,n}/\mathcal B(n/g)-1|\to0`, $`\sup_{n\ge0}|C_{g,n}/\mathcal C(n/g)-1|\to0` and $`\sup_{n\ge1}|D_{g,n}-1|\to0`. No inverse-genus error is claimed in this subclaim.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The original limit statement has its own proof using the three rate estimates with a common threshold. The paper derives convergence from the leading local limit. The measured family is identified by `WP.actual_theorem_one_three`.
:::

:::proof "v5:claim:volume-ratio-limits" (uses := "v5:eq:TL30, v5:eq:TL31, v5:eq:TL50, v5:ext:fixed-cusps, v5:lem:parameter, v5:prop:local-limit")

For growing n compare Phi\_gprime with Phi\_(g−1)third at common h and with Phi\_gdoubleprime at h+1; local masses have ratio one because the standardized center shift is O(h^-1/2). Undo the distinct 2pi² powers and cancel factorials. Replace effective density by n/g using endpoint equivalents. Fixed-cusp limits handle bounded n; a violating-sequence argument proves uniformity.

:::

:::lemma_ "v5:eq:TL50" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.volume_coefficient_identity, WP.V5.Task2.HigherOrder.actual_volume_coefficient_identity") (uses := "v5:eq:intro-Phi")
%%%
source := { document := "paper-v5", spans := #[{ page := "48", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:TL50", citation := "9.17 — Exact coefficient-volume normalization", text := some { path := "source/arxiv-v5/09-extraction.tex", startLine := 319, endLine := 324 } }] }
%%%

*9.17 — Exact coefficient-volume normalization.*

For $`g\ge2,n\ge1`, put $`k=n-1`. Exactly $`[x^k]\Phi_g^{\prime}(x)=V_{g,n}/((2\pi^2)^{3g-3+n}k!)` and $`[x^k]\Phi_{g-1}^{\prime\prime\prime}(x)=V_{g-1,n+2}/((2\pi^2)^{3g-4+n}k!)`. Their factorials coincide and their normalizing powers differ by exactly one.

*Parameters and scope.* All symbols use the original normalized WP generating functions; fixed p≥1, h=2g−2+p unless the statement explicitly sets p=1. The explicit statement specifies all parameter ranges; constants in estimates are uniform over the ranges stated. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The first and third derivatives give both coefficient formulas with index n minus one, the prescribed factorial, and the two different dimensions.
:::

:::proof "v5:eq:TL50"

Differentiate the exponential generating series p times and read the coefficient, retaining its distinct power of2pi² and the common factorial k!.

:::

:::definition "v5:eq:CE1" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.extraction_factorization_complete") (uses := "v5:def:cusp-euler-density, v5:eq:PF1, v5:eq:PF3, v5:eq:TL32")
%%%
source := { document := "paper-v5", spans := #[{ page := "51", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:CE1", citation := "10.1 — Action, amplitude and central Poisson normalization", text := some { path := "source/arxiv-v5/10-sharp-extraction.tex", startLine := 8, endLine := 19 } }] }
%%%

*10.1 — Action, amplitude and central Poisson normalization.*

Fix $`p\ge1`, let $`F_h=\Phi_g^{(p)}` and $`h=2g-2+p`. Factor the explicit marked model as $`\mathcal J_{g,p}(x)=\mathcal J_{g,p}(0)\exp(hS(x))B_p(x)`, where $`S=\log(\mathcal Z(0)/\mathcal Z(Y(x)))` and $`B_p=r^{p/2}\sqrt{A\Theta}/(r(0)^{p/2}\sqrt{A(0)\Theta(0)})`. With $`\mathscr D=x\,d/dx`, these satisfy $`\mathscr DS=\Psi` and $`\mathscr D\log B_p=\beta_p\Psi`. For every integer $`k\ge1`, choose the unique saddle $`h\Psi(x)=k`, and set $`v=\mathscr D\Psi`, $`\sigma^2=hv`, $`M=\min(h,k)`. The exact central Poisson mass is $`\mathfrak p_k=\mathrm e^{-k}k^k/k!`, with $`\mathfrak p_0=1`.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:eq:CE1"

Factor the explicit marked leading model into its value at zero, exponential action, and amplitude; D S=Psi, D log Bp=beta\_p Psi follow from the explicit definitions.

:::

:::theorem "v5:thm:sharp-extraction" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.sharp_extraction, WP.actual_sharp_extraction") (uses := "v5:eq:CG1")
%%%
source := { document := "paper-v5", spans := #[{ page := "51", pdf := some { path := "source/paper-v5.pdf" }, anchor := "thm:sharp-extraction", citation := "10.1 — Uniform Poisson-corrected extraction", text := some { path := "source/arxiv-v5/10-sharp-extraction.tex", startLine := 21, endLine := 32 } }] }
%%%

*10.1 — Uniform Poisson-corrected extraction.*

For every fixed $`p\ge1` there is $`h_p` such that, for $`h\ge h_p` and
uniformly over integers $`k\ge0`,
$$`[z^k]F_h(z)=\frac{\mathcal J_{g,p}(x)}\pi x^{-k}\mathfrak p_k
       \sqrt{\frac{k}{h\mathscr D\Psi(x)}}\,(1+O_p(h^{-1})).`
At $`k=0` take $`x=0`, $`x^{-k}=1` and $`\mathfrak p_0=1`; the
variance factor $`\sqrt{k/(h\mathscr D\Psi(x))}` is one by continuity
along $`k=h\Psi(x)`.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The error bound for the Poisson normalization holds for every natural extraction index, including zero, with fixed positive marking count.
:::

:::proof "v5:thm:sharp-extraction" (uses := "v5:lem:large-indices, v5:lem:small-indices")

Combine independently proved large- and small-index cases; only a fixed finite marked-expansion order enters. Do not infer this proof from the stronger all-order canonical theorem.

:::

:::definition "v5:eq:CG1" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.extractionQ, WP.poissonCenter") (uses := "v5:eq:CE1")
%%%
source := { document := "paper-v5", spans := #[{ page := "52", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:CG1", citation := "10.3 — Poisson-corrected coefficient leading model", text := some { path := "source/arxiv-v5/10-sharp-extraction.tex", startLine := 44, endLine := 53 } }] }
%%%

*10.3 — Poisson-corrected coefficient leading model.*

For fixed $`p\ge1`, $`h=2g-2+p` and integer $`k\ge1`, let $`h\Psi(x)=k`, $`x=X(Y)` and $`v=\mathscr D\Psi(x)`. Define $`\mathcal Q_{g,p,k}=(\mathcal J_{g,p}(Y)/\pi)x^{-k}\mathfrak p_k\sqrt{k/(hv)}`. At $`k=0`, put $`x=Y=0` and define $`x^{-k}=\mathfrak p_0=\sqrt{k/(hv)}=1` by the stated continuous convention.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:eq:CG1"

Definition; at k=0 use the stated continuous factors.

:::

:::definition "v5:def:canonical-coefficients" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.HigherOrder.gaussianMoment, WP.HigherOrder.gaussianFunctional, WP.HigherOrder.extractionLogPolynomial, WP.HigherOrder.extractionExpPolynomial, WP.HigherOrder.markedTaylorPolynomial, WP.HigherOrder.extractionNumerator, WP.HigherOrder.extractionDenominator, WP.HigherOrder.rawExtractedCoefficient, WP.HigherOrder.extractedCoefficient") (uses := "v5:def:finite-marked-correction-coefficients, v5:eq:CE1, v5:ext:stirling-fixed-order")
%%%
source := { document := "paper-v5", spans := #[{ page := "52", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Finite Gaussian formal rules for extracted coefficients", text := some { path := "source/arxiv-v5/10-sharp-extraction.tex", startLine := 55, endLine := 80 } }] }
%%%

*Finite Gaussian formal rules for extracted coefficients.*

Let $`\mathfrak G_w` send $`w^{2a}` to $`(-1)^a(2a-1)!!` and odd powers to0. Set $`\mathcal N_p(\tau,x)=\mathfrak G_w[\exp\{\sum_{m\ge3}\tau^{m-2}\mathscr D^mS\,w^m/(m!v^{m/2})+\sum_{m\ge1}\tau^m\mathscr D^m\log B_p\,w^m/(m!v^{m/2})\}\sum_{s\ge0}\tau^{2s}\mathcal L_{p,s}(x\mathrm e^{\tau w/\sqrt v})]`. If $`\sqrt{2\pi k}\mathfrak p_k\sim\sum_{i\ge0}s_i k^{-i}`, $`s_0=1`, define $`\mathcal A_{p,j}(Y)=[\tau^{2j}]\mathcal N_p(\tau,X(Y))/(\sum_{i\ge0}s_i\Psi(X(Y))^{-i}\tau^{2i})`. Initially $`0<Y<y_0`. Every coefficient uses finitely many derivatives; endpoint continuation is proved separately.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:def:canonical-coefficients"

At order j only finitely many derivatives enter. Analytic continuation to both endpoints is a theorem, not included in this definition.

:::

:::theorem "v5:thm:canonical-expansion" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.canonical_expansion, WP.V5.Task2.HigherOrder.actual_canonical_expansion") (uses := "v5:def:canonical-coefficients, v5:eq:CG1")
%%%
source := { document := "paper-v5", spans := #[{ page := "52", pdf := some { path := "source/paper-v5.pdf" }, anchor := "thm:canonical-expansion", citation := "10.2 — Uniform expansion at a prescribed cusp count", text := some { path := "source/arxiv-v5/10-sharp-extraction.tex", startLine := 82, endLine := 102 } }] }
%%%

*10.2 — Uniform expansion at a prescribed cusp count.*

For every fixed $`p\ge1` there are constants $`C_p,\mathfrak B_p,c_p,h_p>0`
such that, for $`h=2g-2+p\ge h_p`, every integer $`k\ge0` and
$`0\le K\le c_ph`,
$$`\left|\frac{[z^k]\Phi_g^{(p)}}{\mathcal Q_{g,p,k}}
       -\sum_{j=0}^K\frac{\mathcal A_{p,j}(Y)}{h^j}\right|
 \le\frac{C_p\mathfrak B_p^{K+1}(K+1)!}{h^{K+1}},
 \qquad h\Psi(X(Y))=k,`
where $`\mathcal A_{p,0}=1`.
The coefficients are analytic on one complex neighborhood $`\Omega_p`
of $`[0,y_0]`, with
$`\|\mathcal A_{p,j}\|_{\Omega_p}\le C_p\mathfrak B_p^jj!`, and
$`\mathcal A_{p,j}(0)=\mathcal L_{p,j}(0)`.
For a sufficiently small fixed $`c'_p>0`, truncation at
$`K=\lfloor c'_ph\rfloor` has relative error
$`O_p(\mathrm{e}^{-a_ph})`, uniformly in $`k`, for some $`a_p>0`.
The marking count is fixed. The infinite series need not converge.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The prescribed cusp count expansion includes both coefficient families, a common Gevrey estimate, all allowed truncation orders, and the exponential remainder.
:::

:::proof "v5:thm:canonical-expansion" (uses := "v5:claim:canonical-model-comparison, v5:claim:canonical-overlap, v5:claim:poisson-normalization-gevrey, v5:claim:uniform-gaussian-coordinates, v5:eq:CG11, v5:lem:phase-change, v5:lem:poisson-central")

Use one exponentially accurate marked model, transfer to local complex contours, apply Poisson expansion near zero and Gaussian analytic coordinates elsewhere, divide the exact Poisson normalization, identify the coefficients on the overlap by density, and absorb residual exponential error.

:::

:::lemma_ "v5:claim:leading-model-identification" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.leading_model_identification") (uses := "v5:def:leading-volume, v5:eq:PF1, v5:eq:PF3")
%%%
source := { document := "paper-v5", spans := #[{ page := "53", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Identification of the two absolute leading models", text := some { path := "source/arxiv-v5/11-absolute.tex", startLine := 12, endLine := 35 } }] }
%%%

*Identification of the two absolute leading models.*

For $`g\ge2,n\ge1`, set $`h=2g-1,k=n-1` and $`h\Psi(X(Y))=k`, taking $`x=Y=0` at $`k=0`. The Section11 leading formula equals the introduction formula because $`r=2\Delta`, $`Aar=I/\sqrt\Delta`, $`rA\Theta=\varpi^2` and $`\mathcal Z=\sqrt2I`. Both $`k`-dependent factors have continuous value one at $`k=0`. The $`n=0` Gamma model is the same in both definitions.

*Parameters and scope.* All symbols use the original normalized WP generating functions; fixed p≥1, h=2g−2+p unless the statement explicitly sets p=1. The explicit statement specifies all parameter ranges; constants in estimates are uniform over the ranges stated. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The leading model agrees with the action, density and extraction normalizations. Both factors depending on the extraction index extend continuously with value one at zero. The unmarked gamma formula holds for every genus at least two.
:::

:::proof "v5:claim:leading-model-identification" (uses := "v5:eq:TL32")

Differentiate the kernel at its first root, use Xdoubleprime(v)=−X(v)/v, and identify the exact integral defining varpi². All roots and square roots use the positive branch.

:::

:::theorem "v5:thm:absolute" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.absolute_volume, WP.actual_absolute_volume") (uses := "v5:def:leading-volume")
%%%
source := { document := "paper-v5", spans := #[{ page := "53", pdf := some { path := "source/paper-v5.pdf" }, anchor := "thm:absolute", citation := "11.1 — The leading term", text := some { path := "source/arxiv-v5/11-absolute.tex", startLine := 37, endLine := 51 } }] }
%%%

*11.1 — The leading term.*

There is a constant $`C>0` such that, for all sufficiently large $`g`,
$$`\sup_{n\ge0}\left|\frac{V_{g,n}}{\widehat V_{g,n}}-1\right|
       \le\frac Cg.`
The order $`g^{-1}` is sharp for the leading model Equation 11.1:
$$`\liminf_{g\to\infty}g\sup_{n\ge0}
       \left|\frac{V_{g,n}}{\widehat V_{g,n}}-1\right|
       \ge\frac7{12}-\frac{17}{6\pi^2}>0.`

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* A common threshold and constant work for all cusp counts including zero. Taking the supremum gives the upper estimate. Eventual equality of the entire genus-indexed supremum transfers the sharp liminf with the same strictly positive constant.
:::

:::proof "v5:thm:absolute" (uses := "v5:claim:leading-model-identification, v5:cor:constant, v5:eq:CG13, v5:eq:TL50, v5:ext:fixed-cusp-first-coefficient, v5:ext:fixed-cusps, v5:thm:sharp-extraction")

Use sharp extraction for n≥1, fixed-cusp expansion for n=0 and a proved first-coefficient anchor; a separate large-density coefficient supplies another sharpness witness.

:::

:::proposition "v5:eq:AV5" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.unmarked_first_correction, WP.V5.Task2.HigherOrder.actual_unmarked_first_correction") (uses := "v5:def:leading-volume")
%%%
source := { document := "paper-v5", spans := #[{ page := "54", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:AV5", citation := "11.5 — Unmarked normalized first correction and sharpness witness", text := some { path := "source/arxiv-v5/11-absolute.tex", startLine := 88, endLine := 92 } }] }
%%%

*11.5 — Unmarked normalized first correction and sharpness witness.*

For integer genus $`g\to\infty`, with $`\widehat V_{g,0}=\Gamma(2g-2)(4\pi^2)^{2g-3}/\sqrt{\pi g}` in the original volume normalization,

$$`\frac{V_{g,0}}{\widehat V_{g,0}}=1+\frac1g\left(\frac7{12}-\frac{17}{6\pi^2}\right)+O(g^{-2}).`

*Parameters and scope.* Integer g≥2, tending to infinity; n is exactly0. The leading model and WP volume use the original normalization. There exist a remainder constant and genus threshold independent of g; no uniform-in-growing-n claim is made.

*Formalization boundary.* The unmarked volume has the stated first correction and a uniform quadratic remainder for the same joint theory whose measured identification holds for genus at least two.
:::

:::proof "v5:eq:AV5" (uses := "v5:cor:constant, v5:ext:fixed-cusp-first-coefficient, v5:ext:fixed-cusps")

Identify the previously undetermined universal fixed-cusp leading constant from the independent prefactor. The proved Liu–Xu first correction at two cusps and the MZ adjacent-cusp first-coefficient differences determine c0. Insert that value into the fixed-cusp expansion at n=0. This is source analysis only, not a new proof or external admission.

:::

:::proposition "v5:claim:volume-ratio-rate" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.volume_ratios, WP.actual_theorem_one_three") (uses := "v5:def:volume-ratios")
%%%
source := { document := "paper-v5", spans := #[{ page := "54", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Uniform inverse-genus volume-ratio error", text := some { path := "source/arxiv-v5/11-absolute.tex", startLine := 115, endLine := 189 } }] }
%%%

*Uniform inverse-genus volume-ratio error.*

There are absolute $`C_0,g_0>0` such that for every natural $`g\ge g_0` the three suprema in the leading ratio limits are each at most $`C_0/g`. The domains are $`n\ge0` for B,C and $`n\ge1` for D. This stronger clause has its own proof from sharp extraction.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The first part of `WP.actual_theorem_one_three` gives a single constant and threshold. The first two ratios include zero cusps. The third requires at least one cusp.
:::

:::proof "v5:claim:volume-ratio-rate" (uses := "v5:eq:PF3, v5:eq:PF7, v5:eq:TL50, v5:ext:fixed-cusps, v5:lem:parameter, v5:thm:sharp-extraction")

Use sharp extraction on (g,1),(g−1,3) at the common saddle; the Poisson and variance terms cancel. For (g,2) shift the saddle and control v ratio and model action by bounded Psi²/v and logarithmic derivatives. Use the k=0 conventions directly. Replace density using a globally bounded (1+λ) log-profile derivative; fixed n=0 and D exact ratio finish.

:::

:::proposition "v5:eq:AV6" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.unmarked_reduction, WP.cuspCorrection, WP.actual_unmarked_reduction") (uses := "v5:def:leading-volume")
%%%
source := { document := "paper-v5", spans := #[{ page := "55", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:AV6", citation := "11.6 — Exact unmarked dilaton reduction and model conversion", text := some { path := "source/arxiv-v5/11-absolute.tex", startLine := 193, endLine := 215 } }] }
%%%

*11.6 — Exact unmarked dilaton reduction and model conversion.*

For $`g\ge2` and $`h=2g-1`, $`V_{g,0}=V_{g,1}\mathsf C_0(h-1;0)/(4\pi^2(h-1))` and $`\widehat V_{g,1}/(4\pi^2(h-1)\widehat V_{g,0})=\sqrt{1+1/h}`. Here the second argument of $`\mathsf C_0` is $`Y=0`, and exactly $`\mathsf C_0(h-1;0)=A(0)^{-1}\sum_{d\ge1}b_d(0)c_{g,1}(d;0)`. The child complexity is h, so only a one-marking remainder is needed.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Both measured volumes are identified on the same stable family at every genus at least two. The correction factor is the defined unmarked cusp correction and the exact quotient of the two leading models is retained.

Background links: {bpref "v5:ext:dilaton-volume-polynomial"}[v5:ext:dilaton-volume-polynomial].
:::

:::proof "v5:eq:AV6" (uses := "v5:eq:TL12")

Apply TL12 at p=0 and Y=0, undo r=pi²/2,A=1/pi², or use Do–Norbury Theorem2. The second identity follows exactly from the leading Gamma expressions. The scalar expansion uses a one-marking child and needs no unmarked harmonic comparison.

:::

:::definition "v5:def:absolute-correction-coefficients" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.HigherOrder.absoluteCoefficient, WP.HigherOrder.unmarkedCoefficient, WP.HigherOrder.canonicalUnmarkedSeries, WP.HigherOrder.unmarkedProduct") (uses := "v5:def:canonical-coefficients, v5:def:finite-marked-correction-coefficients, v5:def:formal-hierarchy")
%%%
source := { document := "paper-v5", spans := #[{ page := "55", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Finite rules for absolute-volume coefficients including n=0", text := some { path := "source/arxiv-v5/11-absolute.tex", startLine := 217, endLine := 230 } }] }
%%%

*Finite rules for absolute-volume coefficients including n=0.*

Define $`A_j(g,0)=a_{0,j}` by the finite-order formal identity $`1+\sum_{j\ge1}a_{0,j}t^j=(1+t)^{1/2}\mathsf C_0(t/(1-t);0)(1+\sum_{j\ge1}\mathcal L_{1,j}(0)t^j)`, where $`t=1/(2g-1)` and the second scalar argument is $`Y=0`. For $`n\ge1`, put $`A_j(g,n)=\mathcal A_{1,j}(Y_{g,n})`, where $`(2g-1)\Psi(X(Y_{g,n}))=n-1`. Thus the unmarked scalar uses complexity $`h-1` and the marked child uses h.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:def:absolute-correction-coefficients"

For n≥1 evaluate the canonical extracted coefficient at its exact saddle. For n=0 multiply sqrt(1+t), the shifted scalar C0(t/(1−t);0), and the marked zero-end coefficient series, retaining only finite coefficients.

:::

:::proposition "v5:prop:quantitative-local" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.quantitative_cusp_local, WP.actual_quantitative_cusp_local") (uses := "v5:def:coefficient-probability-model")
%%%
source := { document := "paper-v5", spans := #[{ page := "143", pdf := some { path := "source/paper-v5.pdf" }, anchor := "prop:quantitative-local", citation := "E.1 — Quantitative uniform local limit", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 31, endLine := 42 } }] }
%%%

*E.1 — Quantitative uniform local limit.*

Fix $`p\ge1`, and use $`h,\mu,\sigma` from Equation 9.4. There are
constants $`C_p,\kappa_p>0` such that, with $`M=\min(h,\mu)`,
$$`\sup_{k\in\mathbb Z}
 \left|\sigma\mathbb P_x(N=k)-
 \frac{\mathrm{e}^{-(k-\mu)^2/(2\sigma^2)}}{\sqrt{2\pi}}\right|
 \le C_p M^{-\kappa_p},`
whenever $`M` is sufficiently large, uniformly for $`0<x<x_c`.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* For every fixed positive p the constants precede genus and radius. The error uses the minimum of complexity and mean, the whole open subcritical interval, and every integer index with zero mass on the negative half-line.
:::

:::proof "v5:prop:quantitative-local" (uses := "v5:claim:slit-propagation, v5:eq:QL2, v5:eq:QL5, v5:eq:TL30, v5:eq:TL36, v5:ext:fourier")

Integrate TL30 on real tilts to obtain QL2 uniformly in all regimes; use explicit slit transfer on radius4T with T²=log(M)/80, then integer Fourier inversion and the integrated tail. One may take kappa\_p=min(c0,1/2)/80. This polynomial M-rate is weaker than sharp extraction and QL6 is an unused illustration.

:::

:::lemma_ "v5:eq:QL2" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.real_mgf_error, WP.V5.Task2.HigherOrder.actual_real_mgf_error") (uses := "v5:def:coefficient-probability-model")
%%%
source := { document := "paper-v5", spans := #[{ page := "143", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:QL2", citation := "E.2 — Uniform real-tilt error up to the normalized square-root window", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 44, endLine := 64 } }] }
%%%

*E.2 — Uniform real-tilt error up to the normalized square-root window.*

Fix $`p\ge1`. Let $`Z=(N-\mu)/\sigma`, $`\mathcal L(z)=\mathbb E_x\mathrm e^{zZ}` and $`M=\min(h,\mu)`. There exist $`c,C_p>0` and a large-M threshold, independent of $`x\in(0,x_c)`, such that the real moment generating function is defined for $`|u|\le c\sqrt M` and $`|\log\mathcal L(u)-u^2/2|\le C_pM^{-1/2}(|u|+|u|^3)` throughout that interval. The finite-genus error in the leading logarithmic derivative is integrated, never differentiated.

*Parameters and scope.* All symbols refer to the exact actual normalized objects in the source; the statement specifies its fixed and varying parameters. Constants and thresholds precede all uniformly controlled parameters; allowed dependencies on a fixed marking count or fixed order are stated explicitly.

*Formalization boundary.* The real exponential series is summable throughout the stated square root window, with the linear plus cubic error in the centered logarithm.
:::

:::proof "v5:eq:QL2" (uses := "v5:eq:TL30, v5:eq:TL36")

Integrate TL38. Near0 use Psi and its first two Euler derivatives comparable to x. At interior weights use compactness. Near criticality sigma is comparable to sqrt(h)/epsilon, and a sufficiently small normalized tilt keeps the critical distance comparable to epsilon.

:::

:::proposition "v5:claim:slit-propagation" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.Repr2.slit_propagation_complete, WP.V5.Task2.HigherOrder.Repr2.realSlit, WP.V5.Task2.HigherOrder.Repr2.slitDisk, WP.V5.Task2.HigherOrder.Repr2.SlitDirichletWeight, WP.V5.Task2.HigherOrder.Repr2.slitGreen")
%%%
source := { document := "paper-v5", spans := #[{ page := "143", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Explicit slit harmonic measure transfer to imaginary arguments", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 66, endLine := 91 } }, { citation := "Source convention or proof step — Explicit slit harmonic measure transfer to imaginary arguments", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 542, endLine := 564 } }, { citation := "Source convention or proof step — Explicit slit harmonic measure transfer to imaginary arguments", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 920, endLine := 934 } }] }
%%%

*Explicit slit harmonic measure transfer to imaginary arguments.*

If a holomorphic function on $`|z|\le4T` has modulus at most B there and at most b on the real slit $`[-T,T]`, with $`0<b\le B`, the slit harmonic measure is at least1/2 on $`|z|\le T`, hence $`|f(it)|\le\sqrt{bB}` for $`|t|\le T`. The explicit comparison uses $`G(w)=\log|w+\sqrt{w^2-1}|`, inner bound $`\log(1+\sqrt2)` and outer lower bound $`\log(4+\sqrt{15})`. For the translated radius16 low-index disk the lower bound is $`1-\log(2+\sqrt5)/\log(16+\sqrt{255})>1/2`; for the small-disk comparison it is $`1-\log4/\log7>1/4`. These explicit geometric estimates are proved in the paper, separately from the classical two-constants primitive.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The registered Green function comparison gives the three slit geometries and the two-constants propagation estimate. The real-axis and integrated Fourier estimates are also verified in QL2 and QL5.
:::

:::proof "v5:claim:slit-propagation" (uses := "v5:ext:two-constants")

Use G(w)=log|w+sqrt(w²−1)| on the unit slit. Compare its outer boundary minimum log(4+sqrt15) and inner bound log(1+sqrt2), deduce harmonic-measure lower bound1/2, and apply two-constants to log|f|. The translated radius16 and small-disk variants are computed with the same Green function.

:::

:::proposition "v5:eq:QL5" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.integrated_characteristic_tail, WP.V5.Task2.HigherOrder.actual_integrated_characteristic_tail")
%%%
source := { document := "paper-v5", spans := #[{ page := "144", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:QL5", citation := "E.5 — Quantitative integrated Fourier tail bound", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 93, endLine := 110 } }] }
%%%

*E.5 — Quantitative integrated Fourier tail bound.*

For every fixed $`p\ge1` there are constants $`c_0,c_1,C>0` such that for sufficiently large $`M=\min(h,\mu)` and every $`1\le T\le c_1\sqrt M`, $`\int_{T<|t|\le\pi\sigma}|\mathbb E_x\mathrm e^{it(N-\mu)/\sigma}|\,dt\le C\mathrm e^{-c_0T^2}+C\mathrm e^{-c_0h}`, uniformly for $`0<x<x_c`. This is an integrated tail estimate from the three-regime Fourier bounds; it does not depend on the quantitative local-limit conclusion.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The integral retains both the Gaussian tail beyond T and the exponentially small term in h up to the full Fourier cutoff.
:::

:::proof "v5:eq:QL5" (uses := "v5:claim:critical-fourier-bounds")

Use zero/one atom bounds away from the critical endpoint. At criticality split the power envelope at sqrt(h) and split its exponent to leave an integrable power; the outer arc is exponentially small uniformly in epsilon.

:::

:::lemma_ "v5:eq:QL6" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.volume_ratio_power_illustration, WP.V5.Task2.HigherOrder.actual_volume_ratio_power_illustration")
%%%
source := { document := "paper-v5", spans := #[{ page := "144", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:QL6", citation := "E.6 — Illustrative weaker power-rate volume ratios", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 119, endLine := 134 } }] }
%%%

*E.6 — Illustrative weaker power-rate volume ratios.*

Let $`\kappa=\min(\kappa_1,\kappa_2,\kappa_3)`, $`h=2g-1`, $`k=n-1`, $`M=\min(h,k)`, and choose $`h\Psi(x)=k`, $`x=X(Y)`. As $`g,n\to\infty`, $`B_{g,n}=\pi^2(1+O(M^{-\kappa}))/(2r(Y))` and $`C_{g,n}=\pi^2(n-1)(1+O(M^{-\kappa}))/(gx)`. The source explicitly labels these weaker power rates an illustration unused elsewhere.

*Parameters and scope.* All symbols use the original normalized WP generating functions; fixed p≥1, h=2g−2+p unless the statement explicitly sets p=1. The explicit statement specifies all parameter ranges; constants in estimates are uniform over the ranges stated. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Both shifted volume ratios have the uniform relative power estimate with a common exponent and threshold.
:::

:::proof "v5:eq:QL6" (uses := "v5:eq:TL30, v5:eq:TL31, v5:prop:quantitative-local")

Repeat the growing-cusp coefficient comparisons with the quantitative LLT at p=1,2,3; the standardized center shift contributes O(g^-1). The source explicitly states that this illustration is not used elsewhere.

:::

:::definition "v5:eq:CE3" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.finiteMarkedRealModel, WP.V5.Task2.HigherOrder.finite_marked_model_local") (uses := "v5:claim:fixed-order-marked-expansion, v5:def:finite-marked-correction-coefficients, v5:eq:PF3")
%%%
source := { document := "paper-v5", spans := #[{ page := "144", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:CE3", citation := "E.7 — Finite local marked model", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 149, endLine := 158 } }] }
%%%

*E.7 — Finite local marked model.*

For fixed integer $`K\ge0` and fixed $`p\ge1`, define $`F_{h,[K]}(z)=(\mathcal J_{g,p}(z)/\pi)(1+\sum_{j=1}^K\mathcal L_{p,j}(z)h^{-j})`. This is a locally analytic function near the positive real interval; analyticity on the entire cusp-weight disk is not assumed. The marked theorem gives real relative error $`O_{p,K}(h^{-K-1})`.

*Parameters and scope.* All symbols use the original normalized WP generating functions; fixed p≥1, h=2g−2+p unless the statement explicitly sets p=1. The explicit statement specifies all parameter ranges; constants in estimates are uniform over the ranges stated. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The original register links the definition to the listed declarations. Applications must identify the realization and its normalization. The initial proof depended on unproved inputs. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected. Complete original source proof: Complete finite marked real model and its local source bounds, with the unchanged finite cutoff and actual normalization. No new classical input or desired-result premise is added.
:::

:::proof "v5:eq:CE3"

Define the finite marked expansion on local neighborhoods of the positive axis only; no global cusp-weight disk analyticity is asserted.

:::

:::lemma_ "v5:rev:lem:normalized-radius" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.normalized_radius") (uses := "v5:eq:CE1")
%%%
source := { document := "paper-v5", spans := #[{ page := "144", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem:normalized-radius", citation := "E.2 — Normalized analytic radius and order-geometric derivative bounds", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 175, endLine := 213 } }] }
%%%

*E.2 — Normalized analytic radius and order-geometric derivative bounds.*

Fix $`p\ge1`. There are constants $`c_0,c,C>0` such that for every
$`0<x<x_c`, with $`\varepsilon=1-x/x_c` and
$$`\rho_x=c_0\min(1,\varepsilon),`
the functions
$$`\phi_x(s)=S(x\mathrm{e}^{s})-S(x)-\Psi(x)s,\qquad
 \psi_x(s)=\log B_p(x\mathrm{e}^{s})-\log B_p(x)`
are analytic on $`|s|\le\rho_x` and satisfy
$$`\sup_{|s|\le\rho_x}|\phi_x(s)|+\sup_{|s|\le\rho_x}|\psi_x(s)|\le Cx .`
Consequently, by Cauchy's estimate,
$$`|\mathscr D^mS(x)|\le C\,m!\,x\,\rho_x^{-m}\quad(m\ge2),\qquad
 |\mathscr D^m\log B_p(x)|\le C\,m!\,x\,\rho_x^{-m}\quad(m\ge1).`
Moreover, with $`k=h\Psi(x)`, $`M=\min(h,k)` and $`\sigma^2=h\mathscr D\Psi(x)`,
$$`\sigma\rho_x\ge c\sqrt M,\qquad
 c\,\sigma^2\le hx\rho_x^{-2}\le C\sigma^2 ,`
so that for $`|w|\le\sigma\rho_x`
$$`h\,|\phi_x(w/\sigma)|\le C|w|^2,\qquad |\psi_x(w/\sigma)|\le C|w| ,`
and, for $`m\ge3` and $`m\ge1` respectively,
$$`\begin{aligned}
 \frac{h|\mathscr D^mS(x)|}{\sigma^m}&\le C\,m!\,(\sigma\rho_x)^{2-m}
 \le C\,m!\,c^{2-m}M^{1-m/2},\\
 \frac{|\mathscr D^m\log B_p(x)|}{\sigma^m}&\le C\,m!\,(\sigma\rho_x)^{-m}
 \le C\,m!\,c^{-m}M^{-m/2}.
\end{aligned}`

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The analytic radius and derivative bounds use the same normalized scale for every order, uniformly up to both ends of the saddle interval.
:::

:::proof "v5:rev:lem:normalized-radius" (uses := "v5:eq:TL36, v5:ext:analytic-implicit, v5:ext:cauchy-coefficient, v5:lem:parameter")

Near zero use ordinary analytic inversion, in the interior compactness, and at criticality delta\_z=delta q from the implicit equation for xc−X=delta² alpha. The action/amplitude quotients are bounded log expressions. Cauchy gives factorial derivative bounds; model variance scales and Schwarz order-of-vanishing give normalized disk bounds.

:::

:::lemma_ "v5:eq:CE6" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.HigherOrder.local_comparison_marked_source, WP.V5.Task2.HigherOrder.finite_model_pointwise_comparison, WP.HigherOrder.joint_local_comparison_marked_source, WP.V5.Task2.HigherOrder.joint_finite_model_pointwise_comparison") (uses := "v5:eq:CE3")
%%%
source := { document := "paper-v5", spans := #[{ page := "146", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:CE6", citation := "E.15 — Fixed-order transfer from the real expansion to the central complex contour", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 293, endLine := 313 } }, { citation := "E.15 — Fixed-order transfer from the real expansion to the central complex contour", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 335, endLine := 343 } }, { citation := "E.15 — Fixed-order transfer from the real expansion to the central complex contour", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 354, endLine := 379 } }] }
%%%

*E.15 — Fixed-order transfer from the real expansion to the central complex contour.*

Fix $`p\ge1`, a finite integer $`K\ge0` and a positive cutoff constant $`A_0`, and let $`T^2=A_0\log h`. Define $`\mathcal L_h(w)=\mathrm e^{-kw/\sigma}F_h(x\mathrm e^{w/\sigma})/F_h(x)` and $`\mathcal L_{h,[K]}(w)=\mathrm e^{-kw/\sigma}F_{h,[K]}(x\mathrm e^{w/\sigma})/F_{h,[K]}(x)`, where $`h\Psi(x)=k`. There is $`C^{\prime\prime}>0` independent of K, while the multiplicative constant, genus threshold and admissible lower-bound constant $`C_0` may depend on p,K,A0, such that for $`M\ge C_0\log h` and sufficiently large h, $`\sup_{|t|\le T}|\mathcal L_h(it)-\mathcal L_{h,[K]}(it)|\le C_{p,K}h^{-(K+1)/2+C^{\prime\prime}A_0}`. For every fixed K the finite correction factor has modulus between1/2 and2 on the selected neighborhoods once h is large enough. This is a pointwise complex estimate and is stronger than the integral conclusion of local-comparison.

*Parameters and scope.* All symbols refer to the exact actual normalized objects in the source; the statement specifies its fixed and varying parameters. Constants and thresholds precede all uniformly controlled parameters; allowed dependencies on a fixed marking count or fixed order are stated explicitly.

*Formalization boundary.* The marked source comparison retains the real normalization at the expansion point. D is fixed before K and the logarithmic window parameter. The pointwise bound holds on the full window under the saddle identity, with constants fixed before genus, index and radius.
:::

:::proof "v5:eq:CE6" (uses := "v5:claim:fixed-order-marked-expansion, v5:claim:slit-propagation, v5:rev:lem:normalized-radius")

Use the finite-order real marked error and positivity to get a small real-slit error and common disk bounds with exponents independent of fixed K. The explicit slit harmonic-measure comparison halves the inverse-genus exponent. Only afterward choose Kc large enough and C0 to fit its complex neighborhood.

:::

:::lemma_ "v5:eq:CE5" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.leading_model_central_decay, WP.V5.Task2.HigherOrder.actual_leading_model_central_decay") (uses := "v5:eq:CE1")
%%%
source := { document := "paper-v5", spans := #[{ page := "146", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:CE5", citation := "E.14 — Uniform Gaussian damping of the explicit marked model on the central Fourier arc", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 314, endLine := 333 } }] }
%%%

*E.14 — Uniform Gaussian damping of the explicit marked model on the central Fourier arc.*

Fix $`p\ge1`, let $`h=2g-2+p`, choose the saddle $`h\Psi(x)=k`, set $`M=\min(h,k)` and $`\sigma^2=h\mathscr D\Psi(x)`. There are $`c_*,c^{\prime},C_p>0` and a threshold such that, uniformly for $`x\in(0,x_c)` and sufficiently large M, $`|\mathcal J_{g,p}(x\mathrm e^{it/\sigma})/\mathcal J_{g,p}(x)|\le C_p\mathrm e^{-c^{\prime}t^2}` whenever $`|t|\le c_*\sqrt M`. In the source one can take $`c^{\prime}=1/4` after fixing the small arc and the threshold.

*Parameters and scope.* All symbols refer to the exact actual normalized objects in the source; the statement specifies its fixed and varying parameters. Constants and thresholds precede all uniformly controlled parameters; allowed dependencies on a fixed marking count or fixed order are stated explicitly.

*Formalization boundary.* The central leading transform on the realized theory is analytic on the stated disk and has uniform Gaussian decay on the imaginary window with exponent minus one quarter.
:::

:::proof "v5:eq:CE5" (uses := "v5:rev:lem:normalized-radius")

The real part of the normalized action is−t²/2 plus even Taylor terms of order at least4; normalized-radius derivative bounds make their sum O(t^4/M). Odd terms are imaginary. The real log-amplitude change is O(t²/M). Fix cstar so both errors are absorbed.

:::

:::lemma_ "v5:lem:local-comparison" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.HigherOrder.local_comparison, WP.actual_local_comparison") (uses := "v5:def:coefficient-probability-model, v5:eq:CE3")
%%%
source := { document := "paper-v5", spans := #[{ page := "146", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:local-comparison", citation := "E.3 — Fixed-order complex coefficient comparison", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 345, endLine := 352 } }] }
%%%

*E.3 — Fixed-order complex coefficient comparison.*

There are a fixed order $`K_c` and a constant $`C_0` such that, uniformly
for $`M\ge C_0\log h`,
$$`\sigma\mathbb P_x(N=k)=\frac1{2\pi}\int_{-T}^{T}\mathcal L_{h,[K_c]}(it)\,\mathrm dt
 +O(h^{-2}),\qquad T^2=A_0\log h.`

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* A single finite marked order is chosen before the genus and index. At the saddle the mean equals the index. The comparison uses the stated logarithmic lower threshold, symmetric window and inverse-square error for the actual family.
:::

:::proof "v5:lem:local-comparison" (uses := "v5:claim:fixed-order-marked-expansion, v5:claim:slit-propagation, v5:eq:CE6, v5:eq:QL5, v5:ext:fourier, v5:rev:lem:normalized-radius")

Integer Fourier inversion reduces the law to a central standardized contour; QL5 removes the tail. The finite marked model has a disk bound from the normalized radius and small real-axis error from the fixed-order marked theorem. Slit propagation halves the error exponent; choose Kc after the Fourier cutoff constant, then C0.

:::

:::lemma_ "v5:lem:large-indices" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.HigherOrder.extraction_large_indices, WP.actual_extraction_large_indices") (uses := "v5:def:gaussian-model-coefficients, v5:eq:CG1")
%%%
source := { document := "paper-v5", spans := #[{ page := "147", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:large-indices", citation := "E.4 — Large-index Poisson-corrected extraction", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 391, endLine := 393 } }] }
%%%

*E.4 — Large-index Poisson-corrected extraction.*

Fix $`p\ge1` and put $`h=2g-2+p`. There exist $`C_p,h_p>0` such that for all natural $`g` with $`h\ge h_p` and every integer $`k\ge h^{1/4}`, at the unique saddle $`h\Psi(x)=k`, $`|[z^k]\Phi_g^{(p)}/\mathcal Q_{g,p,k}-1|\le C_p/h`. The leading scale is the exact Poisson-corrected one in Equation 10.3.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* For every fixed positive marking count the same inverse-complexity relative error holds throughout the upper range, including equality at the fourth root. The proof restricts the all-index estimate.
:::

:::proof "v5:lem:large-indices" (uses := "v5:claim:poisson-pole-cancellation, v5:eq:CE1, v5:eq:CE5, v5:ext:stirling-fixed-order, v5:lem:local-comparison, v5:rev:lem:normalized-radius")

Expand the central Gaussian model through inverse order three. The principal small-Psi pole of each Gaussian coefficient E\_j is exactly s\_j Psi^-j from the pure Poisson model; divide by the Poisson central expansion to cancel those leading poles. Residual quotient poles are only order j−1, hence every retained term is O(1/h); M^-4≤h^-1 on this range.

:::

:::definition "v5:def:gaussian-model-coefficients" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.gaussianModelCoefficient") (uses := "v5:eq:CE1")
%%%
source := { document := "paper-v5", spans := #[{ page := "147", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Gaussian Fourier coefficient polynomials for the uncorrected action/amplitude model", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 396, endLine := 406 } }] }
%%%

*Gaussian Fourier coefficient polynomials for the uncorrected action/amplitude model.*

With $`b=\log B_p` and $`v=\mathscr D\Psi`, form $`\exp(\sum_{m\ge3}u^{m-2}\mathscr D^{m-1}\Psi\,w^m/(m!v^{m/2})+\sum_{m\ge1}u^m\mathscr D^mb\,w^m/(m!v^{m/2}))`. Define $`E_j(x)` by taking its coefficient of $`u^{2j}` and replacing $`w^{2a}` by $`(-1)^a(2a-1)!!` and odd powers by0. At each j this uses only finitely many derivatives. These are the uncorrected Gaussian model coefficients, rather than the full extracted coefficients containing the marked corrections.

*Parameters and scope.* All symbols refer to the exact actual normalized objects in the source; the statement specifies its fixed and varying parameters. Constants and thresholds precede all uniformly controlled parameters; allowed dependencies on a fixed marking count or fixed order are stated explicitly.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.

Background links: {bpref "v5:def:canonical-coefficients"}[v5:def:canonical-coefficients].
:::

:::proof "v5:def:gaussian-model-coefficients"

Definition by a finite coefficient and Gaussian Fourier functional. The exponential agrees with the action/amplitude factor of CG2 using D^m S=D^(m−1)Psi; the full CG2 also includes the nonconstant marked-amplitude series, so its full coefficient is not E\_j.

:::

:::lemma_ "v5:claim:poisson-pole-cancellation" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.Repr3.poisson_poles_with_joint_local_cutoff, WP.V5.Task2.HigherOrder.Repr3.joint_poisson_poles_with_joint_local_cutoff") (uses := "v5:def:gaussian-model-coefficients")
%%%
source := { document := "paper-v5", spans := #[{ page := "147", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Finite Gaussian model integral and cancellation of its Poisson poles", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 409, endLine := 480 } }] }
%%%

*Finite Gaussian model integral and cancellation of its Poisson poles.*

Fix $`p\ge1`. For integer $`k\ge h^{1/4}`, $`h\Psi(x)=k`, $`M=\min(h,k)`, $`\sigma^2=h\mathscr D\Psi(x)` and $`T^2=A_0\log h` with the previously selected A0, the uncorrected model integral equals $`(2\pi)^{-1}\int_{-T}^T\mathrm e^{-ikt/\sigma}\mathcal J_{g,p}(x\mathrm e^{it/\sigma})/\mathcal J_{g,p}(x)\,dt=(2\pi)^{-1/2}(1+\sum_{j=1}^3E_j(x)h^{-j}+O_p(M^{-4}+h^{-2}))`. For each fixed j, as $`x\downarrow0`, $`E_j(x)=s_j\Psi(x)^{-j}+O_{p,j}(\Psi(x)^{1-j})`, where $`\sqrt{2\pi k}\mathfrak p_k\sim\sum_{j\ge0}s_jk^{-j}`. Define the formal quotient by dividing $`1+\sum_{j\ge1}E_jh^{-j}` by $`1+\sum_{j\ge1}s_j\Psi^{-j}h^{-j}`. Its coefficients $`R_j` satisfy $`|R_j(x)|\le C_{p,j}(1+\Psi(x)^{1-j})` for j=1,2,3 and all $`0<x<x_c`, and are bounded at criticality. Thus principal Poisson poles cancel order by order; $`h^{-j}R_j=O_p(h^{-1})` for these j when $`k=h\Psi\ge1`, and $`M^{-4}\le h^{-1}` in the stated range.

*Parameters and scope.* All symbols refer to the exact actual normalized objects in the source; the statement specifies its fixed and varying parameters. Constants and thresholds precede all uniformly controlled parameters; allowed dependencies on a fixed marking count or fixed order are stated explicitly.

*Formalization boundary.* The realized local extraction result uses one cutoff for all indices in range. The quotient loses one pole order, stays bounded at the critical end and has the asserted first three correction bounds.
:::

:::proof "v5:claim:poisson-pole-cancellation" (uses := "v5:eq:CE1, v5:eq:CE5, v5:ext:stirling-fixed-order, v5:rev:lem:normalized-radius")

Taylor-expand the model through normalized weights7; odd weights integrate to0, and the radius lemma plus Gaussian damping controls the weight≥8 remainder. At small weight each action factor and amplitude factor has the stated Psi homogeneity. The pure exponential Poisson model identifies the leading Laurent coefficient with sj. Formal division inductively reduces pole order by one; critical derivative limits give the global bound.

:::

:::lemma_ "v5:lem:small-indices" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.HigherOrder.extraction_small_indices, WP.actual_extraction_small_indices") (uses := "v5:eq:CG1")
%%%
source := { document := "paper-v5", spans := #[{ page := "148", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:small-indices", citation := "E.5 — Small-index Poisson-corrected extraction", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 489, endLine := 491 } }] }
%%%

*E.5 — Small-index Poisson-corrected extraction.*

Fix $`p\ge1` and put $`h=2g-2+p`. There exist $`C_p,h_p>0` such that for all natural $`g` with $`h\ge h_p` and every integer $`0\le k\le h^{1/4}`, $`|[z^k]\Phi_g^{(p)}/\mathcal Q_{g,p,k}-1|\le C_p/h`. At $`k=0`, take $`x=0`, $`x^{-k}=\mathfrak p_0=1` and variance factor one.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The lower range includes zero as well as equality at the fourth root, with one constant and a threshold independent of the index. The same coefficient and normalization are used as in the upper range.
:::

:::proof "v5:lem:small-indices" (uses := "v5:claim:fixed-order-marked-expansion, v5:claim:slit-propagation, v5:eq:CE11, v5:eq:CE6, v5:ext:cauchy-coefficient, v5:lem:local-comparison")

For the analytic near-zero finite model factor e^\{2hz\} and use coefficient majorants to compute the explicit polynomial in k/h with O((k+1)^4/h²) error. Its saddle expansion has the same polynomial except the bounded Lp,1(0)/h term. For C0 logh≤k use local comparison; for k≤C0 logh use a separate fixed-order slit argument at radius (k+1)/(2h), including literal k=0.

:::

:::lemma_ "v5:eq:CE11" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.small_index_finite_model_expansion, WP.V5.Task2.HigherOrder.actual_small_index_finite_model_expansion") (uses := "v5:def:finite-marked-correction-coefficients, v5:eq:CE3")
%%%
source := { document := "paper-v5", spans := #[{ page := "148", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:CE11", citation := "E.20 — Finite-model small-index coefficient expansion before saddle normalization", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 493, endLine := 524 } }] }
%%%

*E.20 — Finite-model small-index coefficient expansion before saddle normalization.*

Fix $`p\ge1` and a finite truncation order $`K\ge1` selected as in the local model argument. Near0 write $`S(z)=\mathfrak s_1z+\mathfrak s_2z^2+O(z^3)`, $`\mathfrak s_1=2`, and $`B_p(z)=1+d_1z+O(z^2)`. Uniformly for integers $`0\le k\le h^{1/4}` as h grows, $`k![z^k]F_{h,[K]}(z)/((\mathcal J_{g,p}(0)/\pi)(\mathfrak s_1h)^k)=1+((\mathfrak s_2/\mathfrak s_1^2)k(k-1)+(d_1/\mathfrak s_1)k+\mathcal L_{p,1}(0))/h+O_{p,K}((k+1)^4/h^2)`. The saddle leading expression has the same polynomial excluding $`\mathcal L_{p,1}(0)/h`. Constants may depend on the fixed K, and no K=0 version containing that term is claimed.

*Parameters and scope.* All symbols refer to the exact actual normalized objects in the source; the statement specifies its fixed and varying parameters. Constants and thresholds precede all uniformly controlled parameters; allowed dependencies on a fixed marking count or fixed order are stated explicitly.

*Formalization boundary.* The finite small-index model retains the quadratic phase term and the linear amplitude term. Its remainder is bounded by a constant times the fourth power of k+1 divided by the squared complexity.
:::

:::proof "v5:eq:CE11" (uses := "v5:eq:CE1")

Factor exp(s1hz). Convolution of each degree-a analytic multiplier with it gives the falling factorial (k)\_a/(s1h)^a. Evaluate absolute coefficient majorants at k/(s1h); omitted terms start with hz³,h²z⁴,z²,z/h,h^-2. Direct expansion of the exact saddle leading expression matches the retained polynomial.

:::

:::lemma_ "v5:lem:phase-change" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.analytic_phase_change, WP.phaseQuotient, WP.phaseAmplitude")
%%%
source := { document := "paper-v5", spans := #[{ page := "149", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:phase-change", citation := "E.6 — Analytic Poisson phase change", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 593, endLine := 611 } }] }
%%%

*E.6 — Analytic Poisson phase change.*

Let $`S` be analytic near zero with $`S(0)=0` and $`S'(0)=s>0`, and let
$`x=x(\nu)` be the solution of $`xS'(x)=\nu` near zero, so that
$`x=\nu/s+O(\nu^2)`. There is a jointly analytic map $`z=Z(u,\nu)` on a fixed
polydisk, with $`Z(0,\nu)=0`, such that
$$`S(z)-\nu\log z=u-\nu\log u+\mathcal H(\nu),\qquad
 \mathcal H(\nu)=S(x)-\nu+\nu\log(\nu/x),\qquad Z(\nu,\nu)=x.`
If $`H` is analytic near zero and
$`f(u,\nu)=H(Z(u,\nu))\,uZ_u(u,\nu)/Z(u,\nu)`, then $`f` is jointly analytic,
including at $`u=0`, and for all sufficiently small $`\nu=k/h`,
$$`[z^k]\mathrm{e}^{hS(z)}H(z)
       =\mathrm{e}^{h\mathcal H(\nu)}[u^k]\mathrm{e}^{hu}f(u,\nu).`

*Parameters and scope.* S is analytic near0, S(0)=0,Sprime(0)=s>0. x(ν) solves xSprime(x)=ν near0. H is any analytic amplitude near0. Z exists on one fixed joint (u,ν) polydisk; the coefficient identity holds for h>0 and integer k≥0 with sufficiently small ν=k/h. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:lem:phase-change" (uses := "v5:claim:phase-change-construction, v5:ext:analytic-implicit, v5:ext:contour-substitution")

Construct analytic c=Sprime(x)=ν/x, write u=z(c+(z−x)eta), divide the double-zero phase residual by (z−x)² and solve for eta by analytic implicit inversion. Invert u(z,ν) jointly since u\_z(0,0)=s. Read logarithms only as log(Z/u), so no individual log singularity is introduced. Change residues to obtain the coefficient identity, and check k=0 separately.

:::

:::lemma_ "v5:claim:phase-change-construction" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.Repr.sourcePhaseConstant, WP.V5.Task2.HigherOrder.Repr.sourcePhaseResidual, WP.V5.Task2.HigherOrder.Repr.sourcePhaseSecondIntegral, WP.V5.Task2.HigherOrder.Repr.sourceEtaTail, WP.V5.Task2.HigherOrder.Repr.sourceEtaEquation, WP.V5.Task2.HigherOrder.Repr.sourceForwardPhase, WP.V5.Task2.HigherOrder.Repr.phase_construction_integral_eta")
%%%
source := { document := "paper-v5", spans := #[{ page := "149", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Analytic double-zero construction of the Poisson phase coordinate", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 613, endLine := 637 } }] }
%%%

*Analytic double-zero construction of the Poisson phase coordinate.*

Under the analytic phase-change lemma hypotheses, let $`xS^{\prime}(x)=\nu`, $`\mathfrak c=S^{\prime}(x)`, $`d=z-x` and $`\phi=S(z)-\mathfrak c z+\nu\log\mathfrak c-\mathcal H(\nu)`. Then $`\phi(x,\nu)=\phi_z(x,\nu)=0`, and $`\phi/d^2=\int_0^1(1-t)S^{\prime\prime}(x+td)\,dt` is jointly analytic. Seeking $`u=z(\mathfrak c+d\eta)`, the exact phase equation is $`\phi/d^2-\eta+\nu\sum_{m\ge2}(-1)^{m-1}\mathfrak c^{-m}d^{m-2}\eta^m/m=0`. At z=nu=0 its eta derivative is−1 and its solution value is Sprimeprime(0)/2. Hence eta is jointly analytic; since $`u_z(0,0)=s>0`, the inverse Z is jointly analytic on a fixed polydisk, $`u(x,\nu)=\nu` and $`u(z,0)=S(z)`. All logarithms are interpreted through the analytic nonzero quotient Z/u, not separate singular logarithms.

*Parameters and scope.* All symbols refer to the exact actual normalized objects in the source; the statement specifies its fixed and varying parameters. Constants and thresholds precede all uniformly controlled parameters; allowed dependencies on a fixed marking count or fixed order are stated explicitly.

*Formalization boundary.* The analytic coordinate and inverse on a common polydisk satisfy the integral phase equation, the diagonal saddle identity and the zero-parameter normalization. The quotient inside the logarithm is nonzero.
:::

:::proof "v5:claim:phase-change-construction" (uses := "v5:ext:analytic-implicit")

Divide the exact double-zero phase residual by d² and expand log(c+d eta) in the nonvanishing local quotient. Apply the analytic implicit theorem at derivative−1 and then inverse theorem at derivative s.

:::

:::definition "v5:eq:CG8" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.HigherOrder.poissonCentralPolynomial_generating_nat, WP.HigherOrder.poissonCentralPolynomial_natDegree, WP.HigherOrder.poissonCentralPolynomial_constant, WP.centralCoefficient, WP.V5.Task2.HigherOrder.central_polynomial_moments")
%%%
source := { document := "paper-v5", spans := #[{ page := "150", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:CG8", citation := "E.24 — Signed Poisson central polynomial operator", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 663, endLine := 675 } }] }
%%%

*E.24 — Signed Poisson central polynomial operator.*

Define the normalized coefficient operator by
$$`\mathscr P_{h,k}f=k!h^{-k}[u^k]\mathrm{e}^{hu}f(u,\nu),\qquad \nu=k/h.`
Its central polynomial moments are
$$`\mathscr P_{h,k}(u-\nu)^m=h^{-m}T_m(k),\qquad
 \sum_{m\ge0}T_m(k)\frac{t^m}{m!}=\mathrm{e}^{-kt}(1+t)^k.`
Thus $`T_0=1`, $`T_1=0`; for $`m\ge2`, $`T_m` has degree at most
$`\lfloor m/2\rfloor` and zero constant term. Write
$`T_m(k)=\sum_{j=\lceil m/2\rceil}^{m-1}t_{m,j}k^{m-j}`.

*Parameters and scope.* h>0, k∈N, ν=k/h, m∈N; T0=1,T1=0. For m≥2, degree in k≤floor(m/2), constant coefficient zero. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:eq:CG8"

Expand coefficient extraction against e^\{hu\}; its exponential generating function is e^\{−kt\}(1+t)^k. These are signed coefficient polynomials, not probabilistic central moments; T2=−k.

:::

:::lemma_ "v5:lem:poisson-central" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.poisson_central_expansion, WP.poissonOperator, WP.poissonCorrection, WP.centralCoefficient") (uses := "v5:eq:CG8")
%%%
source := { document := "paper-v5", spans := #[{ page := "150", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:poisson-central", citation := "E.7 — Poisson central expansion with a uniform one-factorial remainder", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 677, endLine := 694 } }] }
%%%

*E.7 — Poisson central expansion with a uniform one-factorial remainder.*

Let $`f(u,\nu)` be jointly analytic and bounded by one on a fixed polydisk.
There are $`\nu_0,C>0` such that, uniformly for $`0\le\nu=k/h\le\nu_0` and
$`0\le K\le h/2`,
$$`\begin{split}
 \mathscr P_{h,k}f&=\sum_{j=0}^Kh^{-j}\mathscr T_j[f](\nu)
       +O\!\left(C^{K+1}(K+1)!h^{-K-1}\right),\\
 \mathscr T_0[f]&=f(\nu,\nu),\qquad
 \mathscr T_j[f]=\sum_{m=j+1}^{2j}
 t_{m,j}\nu^{m-j}\frac{\partial_u^mf(\nu,\nu)}{m!}\quad(j\ge1).
 \end{split}`
Moreover $`\|\mathscr T_j[f]\|\le C^{j+1}j!` on a smaller complex disk in
$`\nu`, each $`\mathscr T_j[f]` with $`j\ge1` vanishes at $`\nu=0`, and
$`|\mathscr P_{h,k}f|\le C`.

*Parameters and scope.* h>0, k∈N, ν=k/h∈\[0,ν0\]. f is jointly analytic with sup norm≤1 on a fixed polydisk. All integer0≤K≤h/2 are allowed, including K>k. Constants depend only on the polydisk, never on f,h,k,K. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:lem:poisson-central" (uses := "v5:claim:poisson-central-tail, v5:ext:cauchy-coefficient, v5:ext:stirling")

Taylor expand f about u=ν through degree2K+1. On |u|=ν use exact Poisson damping, p\_k^-1≤C sqrt(k+1), and a Gaussian high-moment estimate for the remainder. Bound retained terms beyond inverse order K using the signed polynomial generating function, factorial ratios and K≤h/2. Cauchy bounds give holomorphic coefficient norms; at k=0 the remainder vanishes.

:::

:::lemma_ "v5:claim:poisson-central-tail" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.Repr2.actualPoissonTaylorTail, WP.V5.Task2.HigherOrder.Repr2.poissonTailFourierMoment, WP.V5.Task2.HigherOrder.Repr2.poisson_central_tail_complete") (uses := "v5:eq:CG8")
%%%
source := { document := "paper-v5", spans := #[{ page := "150", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Uniform high-moment bound for the Poisson coefficient Taylor remainder", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 696, endLine := 715 } }] }
%%%

*Uniform high-moment bound for the Poisson coefficient Taylor remainder.*

Let f be jointly analytic with norm at most1 on the fixed polydisk of the Poisson central lemma. Choose $`\nu_0,r_0>0` with $`2\nu_0<r_0/2`, and a Cauchy radius r0 about every $`u=\nu`. For $`k\ge1`, $`\nu=k/h\le\nu_0` and every allowed $`0\le K\le h/2`, the remainder after Taylor degree $`2K+1`, under normalized coefficient extraction, is bounded by $`Cr_0^{-2K-2}\mathfrak p_k^{-1}\nu^{2K+2}\int_{-\pi}^{\pi}|\theta|^{2K+2}\mathrm e^{-ck\theta^2}\,d\theta\le C_1^{K+1}(K+1)!\nu^{K+1}h^{-K-1}\le C_2^{K+1}(K+1)!h^{-K-1}`. Constants depend only on the fixed polydisk. The estimate remains valid when K exceeds k; at k=0 coefficient extraction is evaluation and this remainder vanishes.

*Parameters and scope.* All symbols refer to the exact actual normalized objects in the source; the statement specifies its fixed and varying parameters. Constants and thresholds precede all uniformly controlled parameters; allowed dependencies on a fixed marking count or fixed order are stated explicitly.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected. Complete original source proof: Complete actual Poisson central-tail estimates with the original Fourier moments, all order and radius ranges. No new classical input or desired-result premise is added.
:::

:::proof "v5:claim:poisson-central-tail" (uses := "v5:ext:cauchy-coefficient, v5:ext:stirling")

Cauchy gives a Taylor remainder bounded by2r0^-2K-2 |u−nu|^2K+2. On the circle |u|=nu, the exact Poisson exponential has damping from1−cos(theta)≥c theta². Combine pk^-1≤C sqrt(k+1) with the even Gaussian high-moment integral; no restriction K≤k is used.

:::

:::lemma_ "v5:eq:CG11" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.Remaining.OrdinaryOriginPhaseData, WP.V5.Task2.HigherOrder.Remaining.MarkedGevreyOneFamily, WP.V5.Task2.HigherOrder.Remaining.poissonLeadingAmplitude, WP.V5.Task2.HigherOrder.Remaining.poisson_side_gevrey_one_family, WP.actual_poisson_side_gevrey_one_family") (uses := "v5:thm:full-expansion")
%%%
source := { document := "paper-v5", spans := #[{ page := "151", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:CG11", citation := "E.27 — Poisson-side finite formula for the extracted coefficient functions", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 741, endLine := 763 } }] }
%%%

*E.27 — Poisson-side finite formula for the extracted coefficient functions.*

On one fixed sufficiently small complex density disk, put $`\nu=\Psi(X(Y))`, $`x=X(Y)`, $`v=\mathscr D\Psi(x)`, and let Z be the analytic Poisson phase map. Define $`f_s(u,\nu)=B_p(Z(u,\nu))\mathcal L_{p,s}(Z(u,\nu))uZ_u/Z` and $`f_0^*(\nu)=B_p(x)\sqrt{\nu/v}`. The latter is bounded away from0 with $`f_0^*(0)=1`. The Poisson-side coefficient candidates are defined by $`\mathcal A_{p,j}(Y)=(f_0^*(\nu))^{-1}\sum_{s=0}^j\mathscr T_{j-s}[f_s](\nu)`. They are analytic at the zero endpoint and $`\mathcal A_{p,j}(0)=\mathcal L_{p,j}(0)`. The marked common norms and the central-operator bound give common Gevrey coefficient/remainder bounds by the convolution inequality $`s!(K-s+1)!\le(K+1)!`. The later overlap theorem identifies these candidates with the Gaussian-defined extracted coefficients; that identification is a distinct background cross-reference at this node.

*Parameters and scope.* All symbols refer to the exact actual normalized objects in the source; the statement specifies its fixed and varying parameters. Constants and thresholds precede all uniformly controlled parameters; allowed dependencies on a fixed marking count or fixed order are stated explicitly.

*Formalization boundary.* The ordinary origin chart uses the same marked amplitudes and the reciprocal of the nonvanishing leading factor. The finite coefficient sum includes both endpoints, with a single disk and factorial bounds for all orders in the actual intersection theory.

Background links: {bpref "v5:claim:canonical-overlap"}[v5:claim:canonical-overlap].
:::

:::proof "v5:eq:CG11" (uses := "v5:lem:phase-change, v5:lem:poisson-central")

Apply the analytic phase substitution to each finite marked amplitude and the uniform Poisson central expansion. Normalize by the nonvanishing saddle amplitude f0star. Positive-order central operators vanish at nu0. Factorial convolution bounds the assembled coefficients. Identification with the previously defined Gaussian A family is established separately, avoiding an implicit definition cycle.

:::

:::proposition "v5:claim:canonical-model-comparison" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.Remaining2.OrdinaryMarkedSourceGerms, WP.V5.Task2.HigherOrder.Remaining2.sourceFiniteModel, WP.V5.Task2.HigherOrder.Remaining2.sourceMarkedFunction, WP.V5.Task2.HigherOrder.Remaining2.sourceCentered, WP.V5.Task2.HigherOrder.Remaining2.sourceModelRelativeError, WP.V5.Task2.HigherOrder.Remaining2.one_joint_linear_order_finite_model, WP.V5.Task2.HigherOrder.Remaining2.joint_one_joint_linear_order_finite_model") (uses := "v5:eq:CG1")
%%%
source := { document := "paper-v5", spans := #[{ page := "151", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — One finite marked model with exponential coefficient error", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 793, endLine := 953 } }] }
%%%

*One finite marked model with exponential coefficient error.*

Fix $`p\ge1`. There is a sufficiently small fixed $`\kappa>0` such that the single finite model $`M_h=J_hP_J`, $`J_h=\mathcal J_{g,p}/\pi`, $`J=\lfloor\kappa h\rfloor`, $`P_J=\sum_{s=0}^J\mathcal L_{p,s}h^{-s}`, satisfies $`|F_h/M_h-1|\le C\mathrm e^{-a_0h}` on the entire real interval and $`\|P_J-1\|\le C/h` on one common complex parameter neighborhood. For $`k\ge\eta h`, $`h\Psi(x)=k`, $`T=\tau\sqrt h`, $`|[z^k]F_h-x^{-k}(2\pi\sigma)^{-1}\int_{-T}^T\mathrm e^{-ikt/\sigma}M_h(x\mathrm e^{it/\sigma})\,dt|\le C\mathcal Q_{g,p,k}\mathrm e^{-ah}`. For the remaining small indices, a fixed zero disk gives exponential comparison with the full model coefficient; the Poisson-range full contour is analytic. All constants are fixed in the order stated in the source and are independent of h,k and the eventual requested output order K.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* One common joint finite model supplies the analytic germs, the order proportional to complexity and the constants with their required strict inequalities. The final exponentially small coefficient comparison is uniform over the entire stated small-density range.
:::

:::proof "v5:claim:canonical-model-comparison" (uses := "v5:claim:slit-propagation, v5:eq:QL5, v5:rev:lem:normalized-radius, v5:thm:full-expansion")

Choose model proportion kappa first, then Poisson radius, switching density, disk d, eta and Fourier tau. For k≥eta h use normalized-radius disk bounds and slit propagation on T=tau sqrt(h); positivity and QL5 control the true tail. For k<eta h use a fixed zero disk and slit harmonic measure>1/4; Cauchy extraction costs only sqrt(k+1), absorbed exponentially. Use the same model throughout.

:::

:::proposition "v5:claim:uniform-gaussian-coordinates" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.Remaining3.SourceModelCertificate, WP.V5.Task2.HigherOrder.Remaining3.gaussianParameterSegment, WP.V5.Task2.HigherOrder.Remaining3.gaussianTiltedParameter, WP.V5.Task2.HigherOrder.Remaining3.gaussianSecondQuotient, WP.V5.Task2.HigherOrder.Remaining3.gaussianNormalizingW, WP.V5.Task2.HigherOrder.Remaining3.GaussianOrdinaryData, WP.V5.Task2.HigherOrder.Remaining3.gaussianPremorseAmplitude, WP.V5.Task2.HigherOrder.Remaining3.gaussianTransformedAmplitude, WP.V5.Task2.HigherOrder.Remaining3.rawGaussianAmplitudeNorm, WP.V5.Task2.HigherOrder.Remaining3.gaussianNumeratorCoefficient, WP.V5.Task2.HigherOrder.Remaining3.fixedMarkedTaylorMonomial, WP.V5.Task2.HigherOrder.Remaining3.fixedAmplitudeCG2Coefficient, WP.V5.Task2.HigherOrder.Remaining3.gaussianExtractedCandidate, WP.V5.Task2.HigherOrder.Remaining3.finiteGaussianAmplitude, WP.V5.Task2.HigherOrder.Remaining3.gaussianIntegral, WP.V5.Task2.HigherOrder.Remaining3.premorseIntegral, WP.V5.Task2.HigherOrder.Remaining3.singlePremorseIntegral, WP.V5.Task2.HigherOrder.Remaining3.segmentIntegral, WP.V5.Task2.HigherOrder.Remaining3.gaussianTaylor, WP.V5.Task2.HigherOrder.Remaining3.poissonR, WP.V5.Task2.HigherOrder.Remaining3.latticeCuspIndex, WP.V5.Task2.HigherOrder.Remaining3.latticeParameter, WP.V5.Task2.HigherOrder.Remaining3.PoissonRControl, WP.V5.Task2.HigherOrder.Remaining3.GaussianConclusions, WP.V5.Task2.HigherOrder.Remaining3.OverlapConclusions, WP.V5.Task2.HigherOrder.Remaining3.joint_gaussian_coordinates_and_overlap, WP.V5.Task2.HigherOrder.Remaining3.gaussian_coordinates_complete, WP.V5.Task2.HigherOrder.Remaining3.joint_wp_gaussian_coordinates_and_overlap, WP.V5.Task2.HigherOrder.Remaining3.joint_wp_gaussian_coordinates_complete") (uses := "v5:thm:full-expansion")
%%%
source := { document := "paper-v5", spans := #[{ page := "153", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Uniform analytic Gaussian coordinates through the critical endpoint", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 955, endLine := 1026 } }] }
%%%

*Uniform analytic Gaussian coordinates through the critical endpoint.*

Fix a switching density $`\nu_*>0`. On the parameter range $`\Psi(X(Y))\ge\nu_*/2`, including $`Y=y_0` after normalization, the phase $`\psi_Y(u)=S(x\mathrm e^{iu/\sqrt v})-S(x)-i\Psi u/\sqrt v` has a jointly analytic normalizing coordinate $`W_Y(u)=u\sqrt{-2\psi_Y(u)/u^2}` with $`W_Y^{\prime}(0)=1` and inverse $`U_Y` on one common disk. Thus $`\psi_Y(U_Y(w))=-w^2/2`. The transformed amplitude of each marked order s has common norm $`C_p(\mathfrak B_p^{\mathrm{FE}})^ss!`. Taylor expansion to degree $`2(K-s)+1`, Gaussian integration and finite contour deformation give total remainder $`CB^{K+1}(K+1)!h^{-K-1}+C\mathrm e^{-ah}` uniformly for $`K\le c_ph`. The numerator coefficients agree with the finite formal Gaussian rule CG2.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The joint source provides the normalized phase, removable quotient, ordinary Gaussian data and coefficient conclusion for every positive marking count with uniform constants. Both the single expansion and its simultaneous overlap are instantiated.
:::

:::proof "v5:claim:uniform-gaussian-coordinates" (uses := "v5:ext:analytic-implicit, v5:ext:cauchy-coefficient, v5:ext:contour-substitution, v5:lem:parameter")

Factor the convergent critical terms in delta, solve delta\_z=delta q jointly in delta and scaled contour coordinate, then apply analytic Morse inversion W\_Y(u)=u sqrt(−2psi\_Y(u)/u²). Deform only finite connectors with positive real w². Common analytic amplitude norms and Gaussian even moments give one-factorial remainders at K≤c\_p h. Fixed-amplitude uniqueness identifies Gaussian formal coefficients; no uniqueness argument is applied to the h-dependent model order.

:::

:::proposition "v5:claim:poisson-normalization-gevrey" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.poisson_normalization_complete") (uses := "v5:eq:CG1")
%%%
source := { document := "paper-v5", spans := #[{ page := "154", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Gevrey expansion of the exact central Poisson divisor", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 1028, endLine := 1052 } }] }
%%%

*Gevrey expansion of the exact central Poisson divisor.*

For integers $`k\ge1`, put $`R(k)=\sqrt{2\pi k}\,\mathfrak p_k`. Its logarithm is exactly $`-\int_0^\infty\mathrm e^{-kt}(1/(\mathrm e^t-1)-1/t+1/2)\,dt/t`. There exist $`c_R,C,B>0` such that R and its inverse have asymptotic expansions with remainders bounded by $`CB^{K+1}(K+1)!k^{-K-1}` for all $`0\le K\le c_Rk`. On $`k\ge(\nu_*/2)h` this gives the required common Gevrey error in powers of $`h^{-1}`, and $`\mathcal Q_{g,p,k}/(\mathcal J_{g,p}(x)x^{-k}/(\pi\sigma))=R(k)/\sqrt{2\pi}` exactly.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected. Complete original source proof: Entire original Poisson normalization and all-order Gevrey estimates. No new classical input or desired-result premise is added.
:::

:::proof "v5:claim:poisson-normalization-gevrey" (uses := "v5:ext:cauchy-coefficient, v5:ext:gamma-integer, v5:ext:log-gamma-binet")

Apply Binet to log R(k). Its kernel has analytic radius2pi and bounded positive-axis tail, giving a factorial Laplace-integral remainder. Finite polynomial Cauchy estimates transfer to exp and inverse at K≤c\_R k. In the Gaussian range k≥(ν\*/2)h, Psi^-1 extends analytically through criticality and the sqrt(2pi) factors cancel.

:::

:::proposition "v5:claim:canonical-overlap" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.Remaining3.SourceModelCertificate, WP.V5.Task2.HigherOrder.Remaining3.gaussianParameterSegment, WP.V5.Task2.HigherOrder.Remaining3.gaussianTiltedParameter, WP.V5.Task2.HigherOrder.Remaining3.gaussianSecondQuotient, WP.V5.Task2.HigherOrder.Remaining3.gaussianNormalizingW, WP.V5.Task2.HigherOrder.Remaining3.GaussianOrdinaryData, WP.V5.Task2.HigherOrder.Remaining3.gaussianPremorseAmplitude, WP.V5.Task2.HigherOrder.Remaining3.gaussianTransformedAmplitude, WP.V5.Task2.HigherOrder.Remaining3.rawGaussianAmplitudeNorm, WP.V5.Task2.HigherOrder.Remaining3.gaussianNumeratorCoefficient, WP.V5.Task2.HigherOrder.Remaining3.fixedMarkedTaylorMonomial, WP.V5.Task2.HigherOrder.Remaining3.fixedAmplitudeCG2Coefficient, WP.V5.Task2.HigherOrder.Remaining3.gaussianExtractedCandidate, WP.V5.Task2.HigherOrder.Remaining3.finiteGaussianAmplitude, WP.V5.Task2.HigherOrder.Remaining3.gaussianIntegral, WP.V5.Task2.HigherOrder.Remaining3.premorseIntegral, WP.V5.Task2.HigherOrder.Remaining3.singlePremorseIntegral, WP.V5.Task2.HigherOrder.Remaining3.segmentIntegral, WP.V5.Task2.HigherOrder.Remaining3.gaussianTaylor, WP.V5.Task2.HigherOrder.Remaining3.poissonR, WP.V5.Task2.HigherOrder.Remaining3.latticeCuspIndex, WP.V5.Task2.HigherOrder.Remaining3.latticeParameter, WP.V5.Task2.HigherOrder.Remaining3.PoissonRControl, WP.V5.Task2.HigherOrder.Remaining3.GaussianConclusions, WP.V5.Task2.HigherOrder.Remaining3.OverlapConclusions, WP.V5.Task2.HigherOrder.Remaining3.joint_gaussian_coordinates_and_overlap, WP.V5.Task2.HigherOrder.Remaining3.joint_wp_gaussian_coordinates_and_overlap") (uses := "v5:eq:CG11")
%%%
source := { document := "paper-v5", spans := #[{ page := "154", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Density identification of extracted coefficients and residual absorption", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 1054, endLine := 1087 } }] }
%%%

*Density identification of extracted coefficients and residual absorption.*

The Poisson coefficients CG11 and Gaussian coefficients CG3 agree on their common density interval $`\nu_*/2<\Psi(X(Y))<\nu_*`, hence by analytic continuation define one family analytic on a complex neighborhood of $`[0,y_0]`. The proof compares expansions at admissible lattice saddles $`h\Psi(X(Y_{h,k}))=k` and uses $`k=\lfloor h\Psi(X(Y))\rfloor` to approximate each fixed Y; it does not assume a fixed Y gives integer k. After the residual exponential rate a is fixed, choose $`c_p` with $`2c_p<1` and $`2c_p\log(\mathrm e/(2c_p))<a`. Then $`B^LL!h^{-L}\ge\exp(-2c_p\log(\mathrm e/(2c_p))h)` for $`L=K+1\le2c_ph`, absorbing the fixed exponential error simultaneously for every allowed K.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The common certificate and Gaussian conclusions are realized together with the integer-lattice overlap, analytic continuation and the common exponential error controls on the same marked source.
:::

:::proof "v5:claim:canonical-overlap" (uses := "v5:claim:canonical-model-comparison, v5:claim:uniform-gaussian-coordinates, v5:lem:parameter, v5:lem:phase-change, v5:lem:poisson-central")

Induct on order and subtract the two uniform expansions on ν\*/2≤Psi≤ν\*. Since k must be integer, approximate a fixed Y by k=floor(hPsi(X(Y))) and use continuity, then analytic identity theorem. Choose c\_p only after fixed exponential rate a, so the residual exp(−ah) is below B^L L!h^-L for every allowed K; select cprime after final B for exponential accuracy.

:::

:::proposition "v5:eq:CG12" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.first_extracted_complete, WP.V5.Task2.HigherOrder.actual_first_extracted_complete")
%%%
source := { document := "paper-v5", spans := #[{ page := "155", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:CG12", citation := "E.29 — Explicit first extracted correction and removable zero pole", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 1090, endLine := 1108 } }] }
%%%

*E.29 — Explicit first extracted correction and removable zero pole.*

With $`b=\log B_p` and $`v=\mathscr D\Psi`, the first extracted correction is $`\mathcal A_{p,1}=\mathcal L_{p,1}-(\mathscr D^2b+(\mathscr Db)^2)/(2v)+(\mathscr Db)\mathscr D^2\Psi/(2v^2)+\mathscr D^3\Psi/(8v^2)-5(\mathscr D^2\Psi)^2/(24v^3)+1/(12\Psi)`. Its apparent pole at zero is removable. Including this term gives relative error $`O_p(h^{-2})` uniformly over every coefficient index.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The first correction includes the Gaussian and Stirling terms. The relative remainder has order h to the power minus two uniformly over all coefficient indices.
:::

:::proof "v5:eq:CG12" (uses := "v5:def:canonical-coefficients, v5:lem:poisson-central, v5:thm:canonical-expansion")

Expand the formal Gaussian rules to tau², use s1=−1/12 and divide by the Poisson series. The Poisson coefficient formula near zero makes the apparent singularity removable; canonical K=1 gives O(h^-2).

:::

:::proposition "v5:eq:CG13" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.first_extracted_critical_complete, WP.V5.Task2.HigherOrder.actual_first_extracted_critical_complete")
%%%
source := { document := "paper-v5", spans := #[{ page := "155", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:CG13", citation := "E.30 — Critical endpoint value of the first extracted coefficient", text := some { path := "source/arxiv-v5/appD-extraction.tex", startLine := 1110, endLine := 1142 } }] }
%%%

*E.30 — Critical endpoint value of the first extracted coefficient.*

For every fixed $`p\ge1`, the first extracted correction extends to the critical endpoint with value $`\mathcal A_{p,1}(y_0)=-p^2/8+p/2-37/60`. In particular $`\mathcal A_{1,1}(y_0)=-29/120`. The normalized derivative limits follow from $`S=-(5/4)\log\varepsilon+\alpha_S(\delta)`, $`\log B_p=(p/4)\log\varepsilon+\alpha_B(\delta)` and $`\varepsilon=\delta^2\alpha(\delta)/x_c`, where all alpha factors are analytic as stated in the source.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The actual first extraction coefficient has the stated quadratic value at the critical endpoint, including minus twenty-nine over one hundred twenty at one marking. The two normalized derivative limits hold at every indicated order.
:::

:::proof "v5:eq:CG13" (uses := "v5:claim:uniform-gaussian-coordinates, v5:eq:CG12, v5:eq:ST13")

Use convergent delta factorizations to evaluate normalized action and log-amplitude derivatives at criticality. Substitute their four limits into the explicit E1 and add tp; Psi^-1 vanishes. This gives −p²/8+p/2−37/60 and in particular−29/120 for p=1.

:::
