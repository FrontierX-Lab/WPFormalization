import Papers.WP.Proof.AlgebraicGeometry.ActualJointScalarIdentities
import Papers.WP.Proof.AlgebraicGeometry.ActualJointScalarBases
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointExpansionLaws
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFourierAndEndpoints
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPrimitiveAndGevrey
import Papers.WP.Proof.Statements
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointComparison
import Papers.WP.Proof.Analysis.LinearMassAllStable
import Papers.WP.Proof.Analysis.LinearMassStable
import Papers.WP.Proof.Comparison.TerminalLogWeight
import Papers.WP.Proof.Analysis.HarmonicCentral
import Papers.WP.Proof.Analysis.LinearMassBounds
import Papers.WP.Proof.Analysis.TerminalUpper
import Papers.WP.Proof.Analysis.UniformKernelMoments
import Papers.WP.Proof.Comparison.ClippedMaxima
import Papers.WP.Proof.Comparison.MaximaRates
import Papers.WP.Proof.Comparison.TerminalWeighted
import Papers.WP.Proof.Intersection.BackgroundDVV
import Papers.WP.Proof.Intersection.CriticalComparison
import Papers.WP.Proof.Intersection.NormalizedContinuity
import Papers.WP.Proof.Intersection.PainleveComparison
import Papers.WP.Proof.Intersection.PositiveRecursion
import Papers.WP.Proof.Intersection.PrimitiveGenusThreeValues
import Papers.WP.Proof.Intersection.PrimitiveGenusTwo
import Papers.WP.Proof.Intersection.PrimitiveInitialUpper
import Papers.WP.Proof.Intersection.PrimitiveLower
import Papers.WP.Proof.Intersection.PrimitiveMajorant
import Papers.WP.Proof.Intersection.PrimitiveNormalized
import Papers.WP.Proof.Intersection.PrimitivePointBounds
import Papers.WP.Proof.Intersection.PrimitiveSeparating
import Papers.WP.Proof.Intersection.PrimitiveSeparatingWeight
import Papers.WP.Proof.Intersection.PrimitiveUpper
import Papers.WP.Proof.Intersection.PureZeroBounds
import Papers.WP.Proof.Intersection.ShiftedRecursion
import Papers.WP.Proof.Intersection.TerminalLower
import Papers.WP.Proof.Marked.Positivity
import Papers.WP.Proof.Statements.Basic
import Papers.WP.Proof.Statements.Comparison
import Papers.WP.Proof.Statements.HarmonicComparison
import Papers.WP.Proof.Statements.IntersectionInterface
import Papers.WP.Proof.Statements.Kernels
import Papers.WP.Proof.Statements.LowerComparison
import Papers.WP.Proof.Statements.PrimitiveBounds
import Papers.WP.Proof.Statements.StringFlow
import Papers.WP.Proof.Statements.TerminalBounds
import Papers.WP.Proof.Statements.UpperComparison
import Papers.WP.Proof.Statements.V5.Foundations.CoreStatements
import Papers.WP.Proof.Statements.V5.Foundations.HarmonicStatements
import Papers.WP.Proof.Statements.V5.Foundations.Repr.ClassicalSpecifications
import Papers.WP.Proof.Statements.V5.Foundations.Repr.CohomologicalDefinitions
import Papers.WP.Proof.Statements.V5.Foundations.ScalarComplements
import Papers.WP.Proof.Statements.V5.Foundations.StringAndKdV
import Papers.WP.Proof.Statements.V5.Foundations.WalkStatements
import Papers.WP.Proof.Statements.Weighted
import Papers.WP.Proof.Weighted.ActiveDimension
import Papers.WP.Proof.Weighted.Definitions
import Papers.WP.Proof.Weighted.GammaEnvelope
import Papers.WP.Proof.Weighted.LabelSum
import Papers.WP.Proof.Weighted.SeparatingMass
import Verso
import VersoManual
import VersoBlueprint

/-! Generated v5 mathematical Blueprint chapter; see audit/v5/targets.json. -/

open Verso.Genre Verso.Genre.Manual Informal

set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.style.emptyLine false

#doc (Manual) "v5: Intersection amplitudes and positive comparison" =>

# v5: Intersection amplitudes and positive comparison

Source: paper v5. Informal statements and proof outlines below do not constitute checked Lean proofs.

:::definition "v5:def:amplitude-state" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.Stable, WP.complexity, WP.dimension, WP.totalDegree, WP.deficit, WP.normInt") (uses := "v5:def:stable")
%%%
source := { document := "paper-v5", spans := #[{ page := "22", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Complexity dimension deficit and zero conventions", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 24, endLine := 32 } }] }
%%%

*Complexity dimension deficit and zero conventions.*

For a stable genus/marking pair set h=2g−2+n,N=3g−3+n,D=Σd\_i,m=N−D; negative or unstable amplitudes vanish.



We use the following notation for a stable pair $`(g,n)` and a degree
tuple $`\mathbf d`: $`h` is the complexity, $`N` the dimension of
$`\overline{\mathcal M}_{g,n}`, and the deficit $`m` is the number of
$`\kappa_1` factors needed to fill up the dimension. Write

$$`h=2g-2+n,\qquad N=3g-3+n,\qquad
D=\sum_{i=1}^n d_i,\qquad m=N-D.`

 Throughout the comparison of Section the source reference uniform-comparison, $`n\ge1`, the pair is stable, and
$`0\le D\le N`. A tuple with a negative degree or an unstable pair has
amplitude zero.

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Under the explicit numerical PsiTheory P, the specified finite intersection/amplitude model is used. Actual common DM/WP realization and identification remain separate and blocked; no realization follows from declaring P.
:::

:::proof "v5:def:amplitude-state"

Introduce exactly the displayed mathematical object and stated conventions; subsequent theorems, rather than this definition, establish its estimates and identifications.

:::

:::definition "v5:eq:H2" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.theta, WP.normalized_kernel_identity") (uses := "v5:def:amplitude-state, v5:def:stable")
%%%
source := { document := "paper-v5", spans := #[{ page := "22", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H2", citation := "4.1 — Rescaled kernels recalled in amplitude notation", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 37, endLine := 43 } }] }
%%%

*4.1 — Rescaled kernels recalled in amplitude notation.*

The two normalized kernels satisfy the same differential identity and define θ\_ℓ as inverse Kbar coefficients.



$$`\bar H_Y(z)=\frac{H_Y(r_Yz)}a,\qquad
\bar K_Y(z)=\frac{K_Y(r_Yz)}a
      =\bar H_Y(z)+\frac23z\bar H_Y'(z),\qquad
\theta_\ell(Y)=[z^\ell]\bar K_Y(z)^{-1}.`

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:H2" (uses := "v5:eq:P2, v5:eq:P9")

Rescaling preserves the exact differential identity. The normalized kernels are exactly the previously defined pair.

:::

:::definition "v5:eq:H3" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.critical_kernels") (uses := "v5:def:amplitude-state, v5:def:stable, v5:eq:H2")
%%%
source := { document := "paper-v5", spans := #[{ page := "22", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H3", citation := "4.2 — Continuous critical endpoint kernel values", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 43, endLine := 47 } }] }
%%%

*4.2 — Continuous critical endpoint kernel values.*

At Y=y0 the normalized kernels and θ\_ℓ have their explicit linear/geometric limiting definitions.



$$`\bar H_{y_0}(z)=1-\frac35z,\qquad \bar K_{y_0}(z)=1-z,\qquad
\theta_\ell(y_0)=1.`

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:H3" (uses := "v5:eq:P10")

Use the locally uniform critical limits and invert 1-z formally.

:::

:::definition "v5:def:intersections" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.Repr.DMFamily, WP.V5.Task2.Foundations.Repr.pureIntegral, WP.V5.Task2.Foundations.Repr.stableMixedIntegral, WP.V5.Task2.Foundations.Repr.geometricPsi") (uses := "v5:def:stable")
%%%
source := { document := "paper-v5", spans := #[{ page := "23", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Actual pure and mixed tautological intersection numbers", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 24, endLine := 33 } }, { citation := "Source convention or proof step — Actual pure and mixed tautological intersection numbers", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 54, endLine := 99 } }] }
%%%

*Actual pure and mixed tautological intersection numbers.*

On the Deligne–Mumford compactification $`\overline{\mathcal M}_{g,n}`, let $`\psi_i=c_1(\mathbb L_i)` be the first Chern class of the cotangent line at the $`i`th marked point and let $`\kappa_1` be the logarithmic Mumford class. For $`d_i,m\in\mathbb N`, the pure and mixed numbers are the orbifold integrals

$$`\left\langle\prod_i\tau_{d_i}\right\rangle_g=\int_{\overline{\mathcal M}_{g,n}}\prod_i\psi_i^{d_i},\qquad\int_{\overline{\mathcal M}_{g,n}}\kappa_1^m\prod_i\psi_i^{d_i}.`

The mixed integral has top degree when $`m+\sum_i d_i=N`; the pure one requires $`\sum_i d_i=N`. Wrong-dimension terms, negative-degree amplitudes and unstable factors in the positive recursion are zero. Explicit genus-zero initial derivatives are separate. The values $`\langle\tau_0^3\rangle_0=1` and $`\langle\tau_1\rangle_1=1/24` and the WP cohomology-class identity are theorems about these integrals, not freely chosen defining fields.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Construct the actual common Deligne-Mumford moduli stack/orbifold, its tautological cotangent and logarithmic kappa classes, top-degree orbifold integration and dimension vanishing; DMClasses alone is not this construction.
:::

:::proof "v5:def:intersections"

This fixes the original mathematical objects and conventions. Constructing their Lean realization is a separate obligation; an abstract interface is not that construction.

:::

:::definition "v5:eq:H4" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.pureC") (uses := "v5:def:amplitude-state, v5:def:intersections, v5:def:stable")
%%%
source := { document := "paper-v5", spans := #[{ page := "23", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H4", citation := "4.3 — Normalization of pure psi intersections", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 55, endLine := 62 } }] }
%%%

*4.3 — Normalization of pure psi intersections.*

Define C\_g(e) with the exact 4^g, odd double-factorials, 3^h and Gamma(h) factors for top-dimensional tuples.



$$`C_g(\mathbf e)=
\frac{4^g\prod_i(2e_i+1)!!}
 {3^{\,2g-2+q}\Gamma(2g-2+q)}
\left\langle\prod_{i=1}^q\tau_{e_i}\right\rangle_g,
\qquad \sum_i e_i=3g-3+q.`

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Under the explicit numerical PsiTheory P, the specified finite intersection/amplitude model is used. Actual common DM/WP realization and identification remain separate and blocked; no realization follows from declaring P.
:::

:::proof "v5:eq:H4"

Introduce exactly the displayed mathematical object and stated conventions; subsequent theorems, rather than this definition, establish its estimates and identifications.

:::

:::definition "v5:def:wp-brackets" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.Repr.halfLengthPolynomial, WP.V5.Task2.Foundations.Repr.geometric_bracket_formula, WP.V5.Task2.Foundations.Repr.ClassicalVolumeIntersection, WP.V5.Task2.Foundations.Repr.classicalVolumeIntersection_of_geometry") (uses := "v5:def:amplitude-state, v5:def:intersections, v5:def:stable, v5:def:wp-volume")
%%%
source := { document := "paper-v5", spans := #[{ page := "23", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Mixed WP brackets and length polynomial", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 71, endLine := 83 } }] }
%%%

*Mixed WP brackets and length polynomial.*

The geometric brackets use the exact odd factorial,4^D,(2π²)^m/m! normalization; the volume polynomial is at 2L.



With $`m=3g-3+n-|\mathbf d|`, our mixed brackets are

$$`[\tau_{d_1}\cdots\tau_{d_n}]_{g,n}
 =\prod_i(2d_i+1)!!\,4^{|\mathbf d|}\frac{(2\pi^2)^m}{m!}
 \int_{\overline{\mathcal M}_{g,n}}\kappa_1^m\prod_i\psi_i^{d_i}.`

Here $`\kappa_1` is the logarithmic Mumford class, $`\psi_i` is the cotangent class, and $`[\omega_{\mathrm{WP}}]=2\pi^2\kappa_1` \[Wolpert\]; see also \[MZ; Section 2\]. Thus

$$`V_{g,n}(2\mathbf L)=\sum_{|\mathbf d|\le3g-3+n}
 [\tau_{d_1}\cdots\tau_{d_n}]_{g,n}
 \prod_i\frac{L_i^{2d_i}}{(2d_i+1)!}.`

Angle brackets below denote unweighted pure-$`\psi` integrals. Intersections of the wrong dimension and negative-degree amplitudes are zero. Unstable factors in the positive recursion are zero; explicitly specified genus-zero initial derivatives are kept separate.

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The exact bracket normalization is defined for DMClasses, but actual tautological classes and the common orbifold integral have not been realized.
:::

:::proof "v5:def:wp-brackets" (uses := "v5:ext:wp-volume-intersection")

Introduce exactly the displayed mathematical object and stated conventions; subsequent theorems, rather than this definition, establish its estimates and identifications.

:::

:::proposition "v5:eq:H5" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.mixed_transform, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_mixed_transform") (uses := "v5:def:amplitude-state, v5:def:intersections, v5:def:stable")
%%%
source := { document := "paper-v5", spans := #[{ page := "23", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H5", citation := "4.4 — Mixed kappa-to-psi transformation", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 86, endLine := 95 } }] }
%%%

*4.4 — Mixed kappa-to-psi transformation.*

For the actual mixed WP brackets, the finite background sum has constraint Σ(k−1)ℓ\_k=m and exact signs/factorials.



$$`\frac{[\tau_{d_1}\cdots\tau_{d_n}]_{g,n}}
 {4^D(2\pi^2)^m}
=\prod_i(2d_i+1)!!
\sum_{\substack{\ell_k\ge0,\ k\ge2\\
                 \sum_{k\ge2}(k-1)\ell_k=m}}
\left\langle\tau_{\mathbf d}\prod_{k\ge2}\tau_k^{\ell_k}\right\rangle_g
\prod_{k\ge2}\frac{((-1)^k/(k-1)!)^{\ell_k}}{\ell_k!}.`

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* The mixed bracket is the actual cohomological intersection with the same factorial and power normalization as the displayed transform.
:::

:::proof "v5:eq:H5" (uses := "v5:ext:mixed-transform")

Specialize the actual mixed kappa-to-psi identity at the explicit factorial background times.

:::

:::definition "v5:eq:H6" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.backgrounds, WP.backgroundDegrees, WP.shifted") (uses := "v5:def:amplitude-state, v5:def:bessel, v5:def:intersections, v5:def:stable")
%%%
source := { document := "paper-v5", spans := #[{ page := "23", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H6", citation := "4.5 — Shifted finite-background amplitudes", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 100, endLine := 108 } }] }
%%%

*4.5 — Shifted finite-background amplitudes.*

For stable (g,n), 0≤Y<y0 and nonnegative deficit, define U^Y by the finite psi-background sum with denominator a^(h+Σℓ\_k).



$$`U^Y_{g,n}(\mathbf d)=\prod_i(2d_i+1)!!
\sum_{\substack{\ell_k\ge0,\ k\ge2\\
                 \sum(k-1)\ell_k=m}}
\left\langle\tau_{\mathbf d}\prod_{k\ge2}\tau_k^{\ell_k}\right\rangle_g
\frac{\prod_{k\ge2}(-X^{(k)}(Y))^{\ell_k}/\ell_k!}
 {a^{h+\sum\ell_k}}.`

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Under the explicit numerical PsiTheory P, the specified finite intersection/amplitude model is used. Actual common DM/WP realization and identification remain separate and blocked; no realization follows from declaring P.
:::

:::proof "v5:eq:H6" (uses := "v5:ext:dvv")

Summing degree-one background insertions by dilaton gives exactly a^(−h−sum l\_k).

:::

:::definition "v5:eq:H7" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.normalized") (uses := "v5:def:amplitude-state, v5:def:stable, v5:eq:H2, v5:eq:H6")
%%%
source := { document := "paper-v5", spans := #[{ page := "23", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H7", citation := "4.6 — Normalized amplitudes", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 112, endLine := 115 } }] }
%%%

*4.6 — Normalized amplitudes.*

Define scriptU=a^h r^m U^Y; its closed-endpoint value is supplied by the positive recursion, not by division by a(y0)=0.



$$`\mathcal U_{g,n}(\mathbf d;Y)=a^h r_Y^m U^Y_{g,n}(\mathbf d).`

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Under the explicit numerical PsiTheory P, the specified finite intersection/amplitude model is used. Actual common DM/WP realization and identification remain separate and blocked; no realization follows from declaring P.
:::

:::proof "v5:eq:H7"

Define this normalization for Y<y0; do not evaluate a negative power at a(y0)=0. The closed endpoint is subsequently supplied by the proved recursion.

:::

:::proposition "v5:claim:finite-string-flow" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.kw_time_flow, WP.V5.Task2.Foundations.finite_shifted_string_flow, WP.V5.Task2.Foundations.actual_finite_shifted_string_flow") (uses := "v5:def:amplitude-state, v5:def:bessel, v5:def:stable, v5:eq:H6")
%%%
source := { document := "paper-v5", spans := #[{ page := "24", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Finite string-flow identification argument", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 117, endLine := 151 } }] }
%%%

*Finite string-flow identification argument.*

The shifted times and the string equation give a derivative hierarchy; initial KMZ equality plus actual fixed-genus analyticity yields equality on the physical interval.



When all degrees vanish, the shifted amplitudes are derivatives of the
cusp generating function. This is the familiar shift of the Kontsevich--Witten (KW) times
along the string flow \[IZ,KMZ\]; the identification of $`\Phi_g` with the
KW free energy at the shifted times $`t_0=x`, $`t_1=0`, $`t_k=(-1)^k/(k-1)!`
is recorded in \[Zog98; Remark 1\], where it is attributed to Dubrovin, and the corresponding deformation in
$`(t_0,t_1)` is used in \[OS; Section 2.4\]. We recall it in the present
normalization. Start with KW
times $`t_0=x,\ t_1=0,\ t_k=-X^{(k)}(0)`, $`k\ge2`. The finite formal
string flow sends them to

$$`t_0'=x-X(Y),\qquad t_1'=1-X'(Y),\qquad
t_k'=-X^{(k)}(Y)\quad(k\ge2).`

 Its vector field is
$`\sum_{k\ge0}t_{k+1}'\partial_{t_k'}-\partial_{t_0'}`. The string
equation makes the genus-$`g` free energy invariant for $`g\ge1`; its
genus-zero anomaly disappears after three $`t_0` derivatives. Since
$`\partial_{t_0}` commutes with this flow, setting $`x=X(Y)` gives

$$`U^Y_{g,n}(0^n)=\Phi_g^{(n)}(x),\qquad
\Phi_g(x)=\sum_{n\ge0}\frac{V_{g,n}}{(2\pi^2)^{3g-3+n}}\frac{x^n}{n!},`

 whenever the amplitude is stable.
Since the flow is evaluated at a finite time, we also give a direct
argument. Here $`a=X'(Y)`. Applying the string and dilaton equations to
the background insertions in {bpref "v5:eq:H6"}[equation 4.5], and using
$`\partial_Y(-X^{(k)}(Y))=-X^{(k+1)}(Y)`, gives
$`\partial_YU^Y_{g,n}(0^n)=a\,U^Y_{g,n+1}(0^{n+1})`, while
$`\partial_Y\Phi_g^{(n)}(X(Y))=a\,\Phi_g^{(n+1)}(X(Y))`. At $`Y=0` the two
families agree for every $`n` by {bpref "v5:eq:H5"}[equation 4.4]; by induction on the
order, all their $`Y`-derivatives at $`Y=0` agree. For fixed $`(g,n)` the
sum {bpref "v5:eq:H6"}[equation 4.5] is finite, so $`U^Y_{g,n}(0^n)` is real analytic on a
neighborhood of $`[0,y_0)`, where $`a>0`; so is $`\Phi_g^{(n)}(X(Y))`, because
$`\Phi_g` has radius of convergence $`x_c` \[ManZ\] and
$`0\le X(Y)<x_c`. Hence {bpref "v5:eq:H8"}[equation 4.7] holds on $`[0,y_0)`; compare the
proof of \[Zog98; Theorem 1\]. Unmarked $`\Phi_g` is used only
for $`g\ge2`. The unstable genus-zero derivatives are separate initial
terms and are not substituted into the positive recursion.

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* The flow has the exceptional initial times, and the stable shifted functions satisfy the derivative and the exact marked identities on the required interval.
:::

:::proof "v5:claim:finite-string-flow" (uses := "v5:eq:H5, v5:eq:H6, v5:ext:dvv, v5:ext:fixed-genus")

Differentiate its finite background sum and use the exact shifted times. String and dilaton give d\_Y U\_g,n(0)=a U\_g,n+1(0). At Y=0 every derivative family agrees with the geometric cusp-series family. The true cusp series has radius xc, so both families are analytic along the full physical interval.

:::

:::proposition "v5:eq:H8" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.string_flow, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_cusp_series, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_string_flow") (uses := "v5:def:amplitude-state, v5:def:bessel, v5:def:stable, v5:eq:H6")
%%%
source := { document := "paper-v5", spans := #[{ page := "24", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H8", citation := "4.7 — String-flow identification with geometric generating functions", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 132, endLine := 136 } }] }
%%%

*4.7 — String-flow identification with geometric generating functions.*

At stable arguments the same shifted amplitude U^Y(0^n) equals Φ\_g^(n)(X(Y)); unmarked Φ is used only for g≥2.



$$`U^Y_{g,n}(0^n)=\Phi_g^{(n)}(x),\qquad
\Phi_g(x)=\sum_{n\ge0}\frac{V_{g,n}}{(2\pi^2)^{3g-3+n}}\frac{x^n}{n!},`

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* The measured cusp coefficients and the complex derivative use the same generating series, with unstable coefficients removed by the original stability convention.
:::

:::proof "v5:eq:H8" (uses := "v5:claim:finite-string-flow")

Equality of the two analytic derivative hierarchies proves the actual generating-function identification, including its stable range.

:::

:::proposition "v5:claim:weighted-dvv-background" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.dvv_per_background, WP.finiteBackgroundAmplitude_dvv, WP.sum_background_external_term, WP.sum_background_nonseparating_term, WP.sum_background_separating_term, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_background_dvv, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_pivot_kernel, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_pure_normalization") (uses := "v5:def:amplitude-state, v5:def:bessel, v5:def:stable, v5:eq:H6")
%%%
source := { document := "paper-v5", spans := #[{ page := "24", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Weighted DVV with background insertions", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 155, endLine := 198 } }] }
%%%

*Weighted DVV with background insertions.*

Summing classical DVV over finite backgrounds gives merger/background/ordered contraction terms with exact double-factorial factors.



We single out the first marking and call it the pivot. Write
$`\langle\!\langle\tau_{d_1}\cdots\tau_{d_q}\rangle\!\rangle_g
=\prod_i(2d_i+1)!!\,\langle\tau_{d_1}\cdots\tau_{d_q}\rangle_g`.
In this normalization the Dijkgraaf--Verlinde--Verlinde equation for the
pivot reads, with $`(-1)!!=1`,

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

For $`d_1=0` and $`d_1=1` this is the string and the dilaton equation.
In the amplitudes {bpref "v5:eq:H6"}[equation 4.5], besides the $`n` external markings, the
intersection numbers contain background insertions: $`\tau_k` with
weight $`t_k=-X^{(k)}(Y)` for $`k\ge2`, and, after the dilaton sum that
produced the factor $`a^{-h-\sum\ell_k}`, also $`\tau_1` with weight
$`t_1=1-a`. Apply the displayed equation with the pivot $`\tau_{d_1}`
and sum over the background. Three kinds of terms appear.

-  The pivot merges with an external marking $`j\ge2`. By the
first term above, this gives $`(2d_j+1)\,U^Y_{g,n-1}(d_1+d_j-1,\ldots)`,
with the background unchanged.

-  The pivot merges with a background insertion $`\tau_k`,
$`k\ge1`. Background insertions carry no double factorial, so the
factor $`2k+1` of the first term is divided by $`(2k+1)!!` and becomes
$`1/(2k-1)!!`. Choosing which of the
$`\ell_k` copies is used turns $`t_k^{\ell_k}/\ell_k!` into
$`t_k\cdot t_k^{\ell_k-1}/(\ell_k-1)!`. The result is

$$`\frac{t_k}{(2k-1)!!}\,U^Y_{g,n}(d_1+k-1,d_2,\ldots,d_n).`

-  Contractions. The two remaining terms give the nonseparating
and separating contributions with coefficient $`1/2`. In the separating
case the background splits between the two components with the binomial
factors of exponential generating functions, so the term is a product of
two amplitudes.

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* The actual background obeys the ordered DVV decomposition including shifted background labels, mergers and both splitting terms.
:::

:::proof "v5:claim:weighted-dvv-background" (uses := "v5:eq:H6, v5:ext:dvv")

Apply ordinary DVV to the true pure-psi factors. Choose and sum a background insertion, preserving factorial/binomial weights.

:::

:::proposition "v5:claim:pivot-kernel-inversion" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.normalized_kernel_finite_inversion, WP.normalized_positive_convolution, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_pivot_kernel") (uses := "v5:def:amplitude-state, v5:def:stable, v5:eq:H2, v5:eq:H6")
%%%
source := { document := "paper-v5", spans := #[{ page := "25", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Finite nilpotent pivot-kernel inversion", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 200, endLine := 212 } }] }
%%%

*Finite nilpotent pivot-kernel inversion.*

Raising the pivot beyond the deficit vanishes, so K\_Y(E) has the true finite inverse from inverse-kernel coefficients.



Let $`E` be the operator raising the pivot degree by one. The terms of
type (b) form $`(1-a)U^Y+\sum_{k\ge2}t_kE^{k-1}U^Y/(2k-1)!!`. Moving them
to the left-hand side and recalling $`t_k=-X^{(k)}(Y)` gives

$$`\left(a+\sum_{k\ge2}\frac{X^{(k)}(Y)}{(2k-1)!!}E^{k-1}\right)U^Y
=K_Y(E)\,U^Y=\bigl(\text{terms of types (a) and (c)}\bigr),`

where we compared with the series {bpref "v5:eq:P1"}[equation 2.1] for $`K_Y`. For a fixed
parent, raising the pivot degree more than $`m` times leaves the
dimension range, so $`E^{m+1}U^Y=0` and $`K_Y(E)` has the finite inverse
$`\sum_{\ell\le m}[z^\ell]K_Y(z)^{-1}E^\ell`. This is how the Taylor
coefficients of $`1/K_Y` enter. Components of the wrong dimension vanish,
and for external complexity $`h\ge2` no exceptional initial tuple occurs.

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* The finite pivot convolution is inverted by the actual kernel coefficients, with terms past the deficit vanishing and the critical endpoint taken by continuity.
:::

:::proof "v5:claim:pivot-kernel-inversion" (uses := "v5:claim:weighted-dvv-background, v5:def:amplitude-state, v5:eq:P1")

Move exactly the background-merger terms to the pivot-operator left side. The pivot operator coefficients are precisely those of K\_Y. Dimension forces E^(m+1)U=0, making the inverse a finite sum.

:::

:::proposition "v5:eq:H9" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.positiveRHS, WP.positive_recursion, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_positive_recursion, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_pivot_kernel") (uses := "v5:def:amplitude-state, v5:def:stable, v5:eq:H2, v5:eq:H7")
%%%
source := { document := "paper-v5", spans := #[{ page := "25", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H9", citation := "4.8 — Exact positive amplitude recursion", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 214, endLine := 228 } }] }
%%%

*4.8 — Exact positive amplitude recursion.*

For h≥2 use the actual merger, handle and ordered separating terms, with θ\_ℓ, exact 1/2 factors and dimension/unstable zero conventions.



$$`\begin{aligned}
\mathcal U_{g,n}(\mathbf d)={}&
\sum_{j=2}^n(2d_j+1)\sum_{\ell=0}^m\theta_\ell
 \mathcal U_{g,n-1}(d_1+d_j+\ell-1,\mathbf d_{\widehat{1,j}})\\
&+\frac12\sum_{\ell=0}^m\theta_\ell
 \sum_{u+v=d_1+\ell-2}
 \mathcal U_{g-1,n+1}(u,v,\mathbf d_{\widehat1})\\
&+\frac12\sum_{\ell=0}^m\theta_\ell
 \sum_{u+v=d_1+\ell-2}
 \sum_{\substack{g_1+g_2=g\\I\sqcup J=\{2,\ldots,n\}}}
 \mathcal U_{g_1,|I|+1}(u,\mathbf d_I)
 \mathcal U_{g_2,|J|+1}(v,\mathbf d_J).
\end{aligned}`

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* The actual amplitudes satisfy the positive recursion for every admissible pivot. Invalid indices vanish and separating terms retain the specified order.
:::

:::proof "v5:eq:H9" (uses := "v5:claim:pivot-kernel-inversion, v5:eq:H7")

Apply the finite inverse to external mergers and the two contractions. The a,r normalization cancels all parameter factors and yields theta\_l with the exact ordered 1/2 terms.

:::

:::proposition "v5:claim:positive-recursion-determination" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.normalized_continuous, WP.normalized_pos_valid_nonempty, WP.normalized_positive_convolution, WP.initial_amplitudes, WP.V5.Task2.Foundations.positive_recursion_unique, WP.joint_normalized_continuous, WP.joint_normalized_pos_valid_nonempty, WP.joint_normalized_positive_convolution, WP.joint_initial_amplitudes, WP.V5.Task2.Foundations.joint_positive_recursion_unique") (uses := "v5:def:amplitude-state, v5:def:stable, v5:eq:H2, v5:eq:H7")
%%%
source := { document := "paper-v5", spans := #[{ page := "25", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Positive recursion determines closed-endpoint amplitudes", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 228, endLine := 241 } }] }
%%%

*Positive recursion determines closed-endpoint amplitudes.*

All child complexities are lower, initial values are fixed and coefficients nonnegative; induction determines the same amplitudes and their continuous pure-psi endpoint.



Here $`\mathbf d_{\widehat{1,j}}` denotes the tuple $`\mathbf d` with the entries $`d_1` and $`d_j` removed, and $`\mathbf d_{\widehat1}` the tuple with $`d_1` removed. The indices $`u` and $`v` are the degrees at the two new markings corresponding to the branches of the node. The last split is ordered. We call the amplitudes on the right of {bpref "v5:eq:H9"}[equation 4.8] the children of the amplitude on the left: a merging or nonseparating child has complexity $`h-1`, and the two factors of a separating term have complexities summing to $`h-1`. The initial values of the recursion, computed directly from
{bpref "v5:eq:H6"}[equation 4.5], are

$$`\mathcal U_{0,3}(0,0,0)=1,\qquad
\mathcal U_{1,1}(1)=\frac18,\qquad
\mathcal U_{1,1}(0)=\frac{\theta_1}{8}.`

 Equations {bpref "v5:eq:H9"}[equation 4.8]--{bpref "v5:eq:H10"}[equation 4.9], with negative degrees and unstable factors set
to zero, determine all amplitudes by increasing $`h`.

By {bpref "v5:eq:P11"}[equation 2.7],

$$`1=\theta_0\le\theta_1\le\cdots\le C_\theta`

 uniformly in $`Y\in[0,y_0]`. Thus every term of {bpref "v5:eq:H9"}[equation 4.8] is nonnegative,
and the continuous endpoint {bpref "v5:eq:H3"}[equation 4.2] defines a positive limiting theory.

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* The base values and ordered convolution on the joint theory are accompanied by uniqueness with the zero conventions, positivity in the valid nonempty range and continuity on the closed interval.
:::

:::proof "v5:claim:positive-recursion-determination" (uses := "v5:eq:H10, v5:eq:H11, v5:eq:H3, v5:eq:H9")

Each child complexity or sum of child complexities is h−1, giving induction. Fixes the actual complexity-one initial values. Every kernel factor is nonnegative. Continuous critical kernel coefficients provide the same endpoint solution.

:::

:::proposition "v5:eq:H10" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.initial_amplitudes, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_initial_amplitudes") (uses := "v5:def:amplitude-state, v5:def:stable, v5:eq:H2, v5:eq:H7")
%%%
source := { document := "paper-v5", spans := #[{ page := "25", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H10", citation := "4.9 — Complexity-one amplitude bases", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 229, endLine := 234 } }] }
%%%

*4.9 — Complexity-one amplitude bases.*

The original bases are Ubar\_0,3(0³)=1, Ubar\_1,1(1)=1/8, and Ubar\_1,1(0)=θ1/8.



$$`\mathcal U_{0,3}(0,0,0)=1,\qquad
\mathcal U_{1,1}(1)=\frac18,\qquad
\mathcal U_{1,1}(0)=\frac{\theta_1}{8}.`

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* The simultaneous initial values include both genus-one cases for the same normalized amplitudes.
:::

:::proof "v5:eq:H10" (uses := "v5:eq:H6, v5:ext:dvv")

Evaluate the finite sum at the complexity-one tuples. Use the actual genus-zero and genus-one intersection bases 1 and 1/24.

:::

:::proposition "v5:eq:H11" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.uniform_kernel_moments") (uses := "v5:def:amplitude-state, v5:def:stable, v5:eq:H2")
%%%
source := { document := "paper-v5", spans := #[{ page := "25", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H11", citation := "4.10 — Uniform positivity of recursion weights", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 237, endLine := 240 } }] }
%%%

*4.10 — Uniform positivity of recursion weights.*

On closed Y, θ0=1≤θ1≤…≤Cθ.



$$`1=\theta_0\le\theta_1\le\cdots\le C_\theta`

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:H11" (uses := "v5:eq:P11")

This is exactly the previously proved monotone bounded theta sequence.

:::

:::definition "v5:eq:H12" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.harmonicCoeff, WP.model, WP.ratio") (uses := "v5:def:amplitude-state, v5:def:stable, v5:eq:H2, v5:eq:H7")
%%%
source := { document := "paper-v5", spans := #[{ page := "25", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H12", citation := "4.11 — Harmonic model and amplitude ratio", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 256, endLine := 261 } }] }
%%%

*4.11 — Harmonic model and amplitude ratio.*

Define A\_m(h), scriptM and R by the exact coefficient and Gamma normalization.



$$`A_m(h)=[z^m]\bar H(z)^{-h},\qquad
\mathcal M_{g,n}(\mathbf d)=3^h\Gamma(h)4^{-g}A_m(h),\qquad
R=\mathcal U/\mathcal M.`

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Under the explicit numerical PsiTheory P, the specified finite intersection/amplitude model is used. Actual common DM/WP realization and identification remain separate and blocked; no realization follows from declaring P.
:::

:::proof "v5:eq:H12" (uses := "v5:lem:kernel-positivity")

The model coefficients A\_m(h) are strictly positive, so the ratio is well-defined.

:::

:::definition "v5:def:harmonic-transition-weights" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.linearQ, WP.linearS₀, WP.V5.Task2.Foundations.amplitudeLabelParameter, WP.V5.Task2.Foundations.amplitude_label_dimension_identity") (uses := "v5:def:amplitude-state, v5:def:stable, v5:eq:H12, v5:eq:H2")
%%%
source := { document := "paper-v5", spans := #[{ page := "25", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Unnormalized harmonic transition weights", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 261, endLine := 264 } }] }
%%%

*Unnormalized harmonic transition weights.*

Define q\_ell,S0 and L=2D+n=3h−2m using the same model coefficient A\_m(h).



All $`A_m(h)` are positive. Define \\\[
q\_\\ell=\\theta\_\\ell\\,\\frac\{A\_\{m-\\ell\}(h-1)\}\{A\_m(h)\},
\\qquad S\_0=\\sum\_\{\\ell=0\}^m q\_\\ell,\\qquad
L=2D+n=3h-2m.

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses. The complete original head is now proved with standard Lean axioms; original types and definitions are kernel-preserved. Completes only the mathematical label-dimension property attached to this definition; existing transition definitions stay unchanged.
:::

:::proof "v5:def:harmonic-transition-weights"

Introduce exactly the displayed mathematical object and stated conventions; subsequent theorems, rather than this definition, establish its estimates and identifications.

:::

:::proposition "v5:eq:H13" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.linearQ, WP.mass_identity") (uses := "v5:def:amplitude-state, v5:def:stable, v5:eq:H12, v5:eq:H2")
%%%
source := { document := "paper-v5", spans := #[{ page := "26", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H13", citation := "4.12 — Exact linear model mass identity", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 265, endLine := 269 } }] }
%%%

*4.12 — Exact linear model mass identity.*

For h≥2 the q\_ℓ-weighted affine function of m−ℓ sums to one.



$$`\sum_{\ell=0}^m q_\ell
\left(1-\frac{2(m-\ell)}{3(h-1)}\right)=1.`

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:H13" (uses := "v5:def:harmonic-transition-weights, v5:eq:H2")

The generating-series expression cancels K inverse against H+(2/3)zH′. The q\_l are precisely the coefficient ratios divided by A\_m(h).

:::

:::proposition "v5:claim:positive-pivot-probability-kernel" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.positive_pivot_probability_kernel, WP.V5.Task2.Foundations.actual_positive_pivot_probability_kernel") (uses := "v5:def:amplitude-state, v5:def:stable, v5:eq:H12, v5:eq:H2, v5:eq:H7")
%%%
source := { document := "paper-v5", spans := #[{ page := "26", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Actual positive-pivot linear probability kernel", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 276, endLine := 296 } }] }
%%%

*Actual positive-pivot linear probability kernel.*

The true counts of mergers and ordered handle pairs combine with the exact mass identity to give mass one and R≥PR.



Dividing {bpref "v5:eq:H9"}[equation 4.8] by the model turns its linear terms into a
weighted sum of the ratios $`R` at the children. We check that these
weights have total mass one when the pivot degree $`d_1` is positive;
this is the meaning of {bpref "v5:eq:H13"}[equation 4.12]. Assume $`g\ge2`; states of genus at
most one are terminal in the argument of Section the source reference uniform-comparison.
A merging child has type $`(g,n-1)` and a nonseparating child type
$`(g-1,n+1)`; both have complexity $`h-1` and deficit $`m-\ell`. Hence the
model ratio of a merging child to its parent is
$`A_{m-\ell}(h-1)/(3(h-1)A_m(h))`, and that of a nonseparating child is four
times larger, because of the factor $`4^{-g}` in {bpref "v5:eq:H12"}[equation 4.11]. The
merging children carry the coefficients $`(2d_j+1)\theta_\ell`, $`j\ge2`,
and there are $`d_1+\ell-1` ordered nonseparating pairs, each with
coefficient $`\theta_\ell/2`. Since $`2D+n=3h-2m`, the total weight is

$$`\sum_{\ell=0}^m q_\ell\,
 \frac{\sum_{j\ge2}(2d_j+1)+2(d_1+\ell-1)}{3(h-1)}
 =\sum_{\ell=0}^m q_\ell\,\frac{3(h-1)-2(m-\ell)}{3(h-1)}=1`

by {bpref "v5:eq:H13"}[equation 4.12]. Thus, for a positive pivot, the linear model weights form
a probability kernel $`P`, and positivity of the separating terms gives
$`R\ge PR`.

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* The sum of the nonnegative child weights is one for a positive pivot, and the weighted child ratios are bounded above by the parent ratio.
:::

:::proof "v5:claim:positive-pivot-probability-kernel" (uses := "v5:eq:H11, v5:eq:H12, v5:eq:H13, v5:eq:H9")

The actual valid merger and ordered handle counts furnish the raw linear weights. The 4^−g model normalization makes the handle child ratio four times a merger child ratio. At a positive pivot the total affine count gives mass exactly one. Discarding nonnegative separating terms yields R≥PR.

:::

:::proposition "v5:eq:H14" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.zeroLinearMass, WP.zero_mass_defect") (uses := "v5:def:amplitude-state, v5:def:stable, v5:eq:H12, v5:eq:H2")
%%%
source := { document := "paper-v5", spans := #[{ page := "26", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H14", citation := "4.13 — Actual all-zero linear mass defect", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 301, endLine := 305 } }] }
%%%

*4.13 — Actual all-zero linear mass defect.*

At the all-zero state the true valid linear mass is s=1+(3−n)A\_m(h−1)/(3(h−1)A\_m(h)).



$$`s=1+\frac{3-n}{3(h-1)}
       \frac{A_m(h-1)}{A_m(h)}.`

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:H14" (uses := "v5:eq:H13, v5:eq:H9")

Correct its formal ell=0 count by removing n−1 invalid zero-zero mergers and a negative handle count. The correction uses the true admissible node pairs and merger zero convention.

:::

:::proposition "v5:eq:H15" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.zero_pivot_mass_uniform_bounds") (uses := "v5:def:amplitude-state, v5:def:stable, v5:eq:H12, v5:eq:H2")
%%%
source := { document := "paper-v5", spans := #[{ page := "26", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H15", citation := "4.14 — Uniform bounds on zero-pivot mass", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 306, endLine := 310 } }] }
%%%

*4.14 — Uniform bounds on zero-pivot mass.*

For g≥2, s≥2/3; s≤1 if n≥3; for n=1,2 the excess is O(h^-1).



$$`s\ge\frac23,\qquad
s\le1\ (n\ge3),\qquad s\le1+O(h^{-1})\ (n=1,2).`

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* The uniform mass bounds include the lower constant, the sharper upper bound from three markings and the inverse complexity loss for one and two markings.
:::

:::proof "v5:eq:H15" (uses := "v5:eq:H14, v5:lem:kernel-positivity")

The exact mass defect has sign 3−n. Positive coefficients of H inverse with constant term one give A\_m(h−1)≤A\_m(h).

:::

:::definition "v5:eq:H16" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.harmonicPGF") (uses := "v5:def:amplitude-state, v5:def:stable, v5:eq:H2")
%%%
source := { document := "paper-v5", spans := #[{ page := "26", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H16", citation := "4.15 — Harmonic law recalled", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 313, endLine := 316 } }] }
%%%

*4.15 — Harmonic law recalled.*

This P\_Y is exactly the same PGF as (2.8), not a new random law.



$$`P_Y(w)=\frac{\bar H_Y(1)}{\bar H_Y(w)}`

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:H16" (uses := "v5:eq:P12")

This is an exact recalled definition of the same law, with no separate input.

:::

:::proposition "v5:eq:H17" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Analysis.harmonicSumMass_central_lower") (uses := "v5:def:amplitude-state, v5:def:stable, v5:eq:H12, v5:eq:H2")
%%%
source := { document := "paper-v5", spans := #[{ page := "26", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H17", citation := "4.16 — Uniform central coefficient lower bound", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 324, endLine := 328 } }] }
%%%

*4.16 — Uniform central coefficient lower bound.*

For each fixed B and |m−3h/2|≤B√h, the integer-lattice probability is ≥c\_B/√h uniformly in Y.

For every fixed B there is c\_B>0, independent of Y and h, at all integer central arguments and all sufficiently large positive h; finitely many valid bounded h are absorbed.

$$`\Pr(S_h=m)\ge c_Bh^{-1/2}
\quad\text{when }|m-3h/2|\le B\sqrt h,`

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:H17" (uses := "v5:eq:P13")

For fixed central B the Gaussian main term is uniformly bounded below and the o(h^−1/2) error can be absorbed.

:::

:::proposition "v5:eq:H18" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.harmonic_bounded_displacement_gaussian") (uses := "v5:def:amplitude-state, v5:def:stable, v5:eq:H12, v5:eq:H2")
%%%
source := { document := "paper-v5", spans := #[{ page := "26", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H18", citation := "4.17 — Relative central estimate at bounded displacement", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 329, endLine := 334 } }] }
%%%

*4.17 — Relative central estimate at bounded displacement.*

For each fixed B and |d|≤B with integer argument 3h/2+d, the displayed Gaussian expression has relative error O\_B(h^-1).

For every fixed B, as integer h→∞, uniformly in closed Y and real displacement |d|≤B for which 3h/2+d is an integer.

$$`\Pr(S_h=3h/2+d)
=\frac{\mathrm{e}^{-d^2/(2h\sigma_Y^2)}}{\sqrt{2\pi h\sigma_Y^2}}
  (1+O_B(h^{-1})),\qquad |d|\le B,`

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* The bounded-displacement estimate is uniform in the amplitude parameter at integer arguments. The relative error is of order 1/h.
:::

:::proof "v5:eq:H18" (uses := "v5:claim:uniform-harmonic-law-inputs, v5:ext:fourier")

Uniform moments allow the characteristic logarithm through fourth order. At bounded lattice displacement, the odd cubic integral vanishes, improving the relative error to O\_B(1/h).

:::

:::proposition "v5:eq:H19" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.harmonic_tilted_saddle") (uses := "v5:def:amplitude-state, v5:def:stable, v5:eq:H12, v5:eq:H2")
%%%
source := { document := "paper-v5", spans := #[{ page := "27", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H19", citation := "4.18 — Uniform tilted lattice saddle estimate", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 336, endLine := 341 } }] }
%%%

*4.18 — Uniform tilted lattice saddle estimate.*

For the positive saddle ρ in a compact analytic tilting family with μ\_Y(ρ)=m/h, the displayed coefficient estimate has uniform relative O(h^-1).

Uniformly in positive tilts rho belonging to one compact subset of the common analytic interval and solving mu\_Y(rho)=m/h; h→∞ through positive integers.

$$`A_m(h)=
\frac{\bar H_Y(\rho)^{-h}\rho^{-m}}{\sqrt{2\pi h\,\rho\mu_Y'(\rho)}}
 (1+O(h^{-1}))`

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* The tilted estimate keeps the mean equation, the positive variance and the uniform relative error on every compact subinterval of admissible radii.
:::

:::proof "v5:eq:H19" (uses := "v5:claim:uniform-harmonic-law-inputs, v5:ext:fourier")

A compact family of positive analytic tilts retains common exponential moments, aperiodicity and positive variance. Fourier inversion at the tilted saddle and odd-term cancellation give relative O(1/h).

:::

:::proposition "v5:eq:H20" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.harmonic_moderate_central_lower") (uses := "v5:def:amplitude-state, v5:def:stable, v5:eq:H12, v5:eq:H2")
%%%
source := { document := "paper-v5", spans := #[{ page := "27", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H20", citation := "4.19 — Moderate central lower bound", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 343, endLine := 347 } }] }
%%%

*4.19 — Moderate central lower bound.*

There is a fixed small c0>0 with probability ≥c h^-1/2 exp(−Cu²/h) for 0≤u≤c0h at lattice arguments.

There exist one sufficiently small c0>0 and uniform c,C>0 such that the lower bound holds at integer lattice arguments with 0≤u≤c0h.

$$`\Pr(S_h=3h/2-u)\ge ch^{-1/2}\mathrm{e}^{-Cu^2/h},
\qquad 0\le u\le c_0h.`

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* The moderate-deviation bound includes the mean, the full linear displacement range and the inverse square root prefactor.
:::

:::proof "v5:eq:H20" (uses := "v5:claim:uniform-harmonic-law-inputs, v5:eq:H19")

Use nearby compact tilts solving the mean equation. The uniformly positive variance makes the rate function quadratic with uniformly bounded second derivative near its minimum.

:::

:::proposition "v5:eq:H21" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Analysis.harmonicSumMass_eq_normalized_coeff") (uses := "v5:def:amplitude-state, v5:def:stable, v5:eq:H12, v5:eq:H2")
%%%
source := { document := "paper-v5", spans := #[{ page := "27", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H21", citation := "4.20 — Exact coefficient-to-probability relation", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 349, endLine := 352 } }] }
%%%

*4.20 — Exact coefficient-to-probability relation.*

A\_m(h)=Hbar(1)^(-h) Pr(S\_h=m).



$$`A_m(h)=\bar H(1)^{-h}\Pr(S_h=m).`

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:H21" (uses := "v5:eq:H12, v5:eq:P12")

Taking the h-fold PGF product identifies its mth coefficient with the lattice probability. Undo the factor Hbar(1)^h to recover A\_m(h).

:::

:::proposition "v5:eq:H22" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.linearS₀, WP.linear_mass_bounds, WP.linear_mass_bounds_stable, WP.linear_mass_bounds_all_stable") (uses := "v5:def:amplitude-state, v5:def:stable, v5:eq:H12, v5:eq:H2")
%%%
source := { document := "paper-v5", spans := #[{ page := "27", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H22", citation := "4.21 — Bounds for total unnormalized linear weight", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 355, endLine := 358 } }] }
%%%

*4.21 — Bounds for total unnormalized linear weight.*

Uniformly in Y and all valid states, S0≤C√h and S0≤Ch/L when L=2D+n≥6.

Uniformly in Y and every valid state; the Ch/L estimate is asserted only when L≥6.

$$`S_0\le C\sqrt h,\qquad S_0\le Ch/L\quad(L\ge6).`

*Parameters and scope.* g,n,d,h,N,D,m and background multiplicities l\_k are as in amplitude-state; sums are finite by the deficit constraint.

*Formalization boundary.* The two uniform bounds extend to complexity one and to the unmarked central coefficient. The second inequality retains the original lower cutoff on L.
:::

:::proof "v5:eq:H22" (uses := "v5:eq:H11, v5:eq:H13, v5:eq:H17, v5:eq:H21")

The L≤sqrt(h) denominator is centrally bounded below. The numerator probability sum is at most one after the actual coefficient conversion. Bound every theta\_l by one uniform constant. For L≥6 its minimum affine factor is (L−3)/(3(h−1)), giving Ch/L.

:::

:::proposition "v5:prop:harmonic" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.harmonic_comparison, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_harmonic_comparison") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H12")
%%%
source := { document := "paper-v5", spans := #[{ page := "27", pdf := some { path := "source/paper-v5.pdf" }, anchor := "prop:harmonic", citation := "5.1 — Uniform harmonic comparison", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 21, endLine := 32 } }] }
%%%

*5.1 — Uniform harmonic comparison.*

For each fixed n≥1, choose C\_n before all stable genera, valid tuples and Y∈\[0,y0\]; retain the asymmetric log² and √h errors.



For every fixed $`n\ge1`, there is a constant $`C_n` such that

$$`-C_n\log^2(h+1)\le
 \log\frac{\mathcal U_{g,n}(\mathbf d;Y)}
 {3^h\Gamma(h)4^{-g}[z^m]\bar H_Y(z)^{-h}}
 \le C_n\sqrt h`

for every stable pair $`(g,n)`, every $`\mathbf d\in\mathbb Z_{\ge0}^n`
with $`|\mathbf d|\le3g-3+n`, and every $`Y\in[0,y_0]`. Here
$`h=2g-2+n` and $`m=3g-3+n-|\mathbf d|`.

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* The same normalized amplitude satisfies both sides of the harmonic comparison for every fixed positive marking count.
:::

:::proof "v5:prop:harmonic" (uses := "v5:eq:H42")

The completed comparison has the exact quantifier order and full degree range of the proposition.

:::

:::definition "v5:def:comparison-state-and-terminal" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.Terminal, WP.V5.Task2.Foundations.closedComparisonState")
%%%
source := { document := "paper-v5", spans := #[{ page := "28", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Valid comparison state and terminal rule", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 49, endLine := 54 } }] }
%%%

*Valid comparison state and terminal rule.*

A state includes closed Y and a valid stable degree tuple; terminal means m=0 or g≤1.



Throughout this section a state is a stable pair $`(g,n)`, $`n\ge1`,
with a degree tuple $`\mathbf d\in\mathbb Z_{\ge0}^n`, $`|\mathbf d|\le3g-3+n`,
and a parameter $`Y\in[0,y_0]`; constants are uniform in $`Y` and in the
state unless stated otherwise. We write $`Z_0` for the number of entries
of $`\mathbf d` equal to zero. A state is terminal if $`m=0` or
$`g\le1`; the random walks below stop there. The proof has three steps.

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:def:comparison-state-and-terminal"

Introduce exactly the displayed mathematical object and stated conventions; subsequent theorems, rather than this definition, establish its estimates and identifications.

:::

:::lemma_ "v5:lem:terminal" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.terminal_bounds, WP.pureC_zero_bounds, WP.terminal_ratio_lower, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_terminal_bounds, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_pure_zero_bounds, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_pi_lower, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_global_upper") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H12, v5:eq:H4")
%%%
source := { document := "paper-v5", spans := #[{ page := "28", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:terminal", citation := "5.2 — Terminal bounds", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 71, endLine := 80 } }] }
%%%

*5.2 — Terminal bounds.*

The three clauses are zero-count pure-psi bounds, a terminal lower bound and an all-state crude exponential upper bound.



There are constants $`c_\psi,C_\psi,c,C>0` with the following properties.

-  For every pure $`\psi` tuple $`\mathbf e` with $`Z_0` zero entries,
$`c_\psi(2/3)^{Z_0}\le C_g(\mathbf e)\le C_\psi2^{Z_0}`, in the normalization
{bpref "v5:eq:H4"}[equation 4.3].

-  At every terminal state, $`R\ge c\,\mathrm e^{-CZ_0}`.

-  At every state, $`R\le\mathrm e^{Ch}`.

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* The geometric terminal bounds include zero deficit and the small-genus cases with simultaneous uniform constants.
:::

:::proof "v5:lem:terminal" (uses := "v5:eq:H23, v5:eq:H25, v5:eq:H26")

Gives clause (i). With m≤Z at g≤1, and R=C at m=0, gives clause (ii). Gives the global crude upper bound, clause (iii).

:::

:::proposition "v5:eq:H23" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.pureC_zero_bounds, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_pure_zero_bounds") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H4")
%%%
source := { document := "paper-v5", spans := #[{ page := "28", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H23", citation := "5.1 — Zero-entry extension of primitive bounds", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 83, endLine := 86 } }] }
%%%

*5.1 — Zero-entry extension of primitive bounds.*

For all pure psi tuples the normalized intersection lies between cψ(2/3)^Z0 and Cψ 2^Z0.



$$`c_\psi(2/3)^{Z_0}\le C_g(\mathbf e)\le C_\psi2^{Z_0},`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* The top-degree comparison uses the geometric pure descendant with the same zero entries and uniform constants.
:::

:::proof "v5:eq:H23" (uses := "v5:eq:primitive-string, v5:ext:dvv, v5:lem:primitive-bounds")

Remove ones, then zeros; each normalized string mass lies in \[2/3,2\]. The positive core lies in \[1/6,1\]. Retain the exact genus-zero and terminal genus-one bases.

:::

:::proposition "v5:eq:H24" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.piSigned, WP.endpoint_normalization_general, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_pi_amplitude, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_pi_comparison") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H4")
%%%
source := { document := "paper-v5", spans := #[{ page := "28", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H24", citation := "5.2 — Unit-kernel comparison amplitudes", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 101, endLine := 106 } }] }
%%%

*5.2 — Unit-kernel comparison amplitudes.*

The theta≡1 recursion is realized by the finite tau\_2 background with exact 3^m/m! factor.



$$`\mathcal U^{\rm PI}_{g,n}(\mathbf d)
=\frac{3^m}{m!}\prod_i(2d_i+1)!!
\left\langle\tau_{\mathbf d}\tau_2^m\right\rangle_g.`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* The endpoint amplitude uses the extra degree-two marks and the same normalized ratio on the marked comparison range.
:::

:::proof "v5:eq:H24" (uses := "v5:eq:H6, v5:ext:dvv")

The background t2=3,t1=tk≥3=0 realizes the unit-kernel recursion exactly. Its finite background specialization has precisely 3^m/m! times the odd-factorial weighted psi integral.

:::

:::proposition "v5:eq:H25" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.ratio_pi_uniform_lower, WP.endpoint_normalization_general, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_pi_lower, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_pi_amplitude") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H12, v5:eq:H4")
%%%
source := { document := "paper-v5", spans := #[{ page := "28", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H25", citation := "5.3 — Primitive lower comparison for the amplitude ratio", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 114, endLine := 118 } }] }
%%%

*5.3 — Primitive lower comparison for the amplitude ratio.*

For the compact kernel coefficient base B, R≥C\_g(d,2^m)(3/(5B))^m.



$$`R\ge C_g(\mathbf d,2^m)
       \left(\frac3{5B}\right)^m.`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* A single constant works on the entire marked range with exactly the stated deficit dependence.
:::

:::proof "v5:eq:H25" (uses := "v5:claim:common-rescaled-analytic-disk, v5:eq:H11, v5:eq:H24, v5:eq:H4, v5:eq:H9")

Its initial values are bounded above by those of the actual amplitudes. Positive induction compares the actual theta≥1 recursion with the unit-kernel recursion. Supplies theta\_l≥1 uniformly. Converts the pure-psi factor to C\_g(d,2^m). A uniform inverse-H coefficient base B bounds A\_m(h) by B^m(h)\_m/m!.

:::

:::proposition "v5:eq:H26" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Analysis.ratio_uniform_global_upper, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_global_upper") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H12")
%%%
source := { document := "paper-v5", spans := #[{ page := "29", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H26", citation := "5.4 — Global crude exponential comparison", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 122, endLine := 125 } }] }
%%%

*5.4 — Global crude exponential comparison.*

One constant bounds R≤exp(Ch) over every valid state and closed Y.



$$`R\le \mathrm{e}^{Ch}.`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* The global exponential bound for the actual ratio holds uniformly on the closed parameter interval.
:::

:::proof "v5:eq:H26" (uses := "v5:claim:common-rescaled-analytic-disk, v5:eq:H23, v5:eq:H6, v5:eq:H7, v5:lem:kernel-positivity")

Take the actual finite-background absolute majorant. Normalize the same finite sum before estimating. Every pure-psi term is bounded by C·2^Z. A common analytic germ for the absolute background majorant admits one fixed z\_\* with B\_Y(z\_\*)≤1/2. The uniformly positive first logarithmic H coefficient bounds A\_m(h) below by (ch)^m/m!.

:::

:::lemma_ "v5:lem:lower" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.comparison_lower, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_comparison_lower") (uses := "v5:def:comparison-state-and-terminal, v5:def:harmonic-transition-weights, v5:eq:H12")
%%%
source := { document := "paper-v5", spans := #[{ page := "29", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:lower", citation := "5.3 — Lower bound", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 147, endLine := 152 } }] }
%%%

*5.3 — Lower bound.*

The lower comparison is uniform over all valid states, not only fixed n, and retains the initial zero-count factor.



There are constants $`c,C>0` such that, at every state,

$$`R\ge c\exp\{-C(Z_0+\log(h+1))\log(h+1)\}.`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* The all-state lower comparison applies to the actual amplitudes with absolute constants independent of the marked tuple and parameter.
:::

:::proof "v5:lem:lower" (uses := "v5:eq:H29")

The completed mass-weighted walk bound is exactly the lemma.

:::

:::proposition "v5:claim:mass-weighted-terminal-expectation" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.mass_weighted_terminal_expectation, WP.V5.Task2.Foundations.actual_mass_weighted_terminal_expectation") (uses := "v5:def:comparison-state-and-terminal, v5:def:harmonic-transition-weights, v5:eq:H12, v5:eq:H30")
%%%
source := { document := "paper-v5", spans := #[{ page := "29", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Mass-weighted terminal comparison", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 154, endLine := 169 } }] }
%%%

*Mass-weighted terminal comparison.*

Normalize actual linear weights by their actual mass and stop by decreasing complexity; iterated positivity bounds R by the mass-weighted terminal expectation.



Since the separating terms of {bpref "v5:eq:H9"}[equation 4.8] are nonnegative, $`R` is at
least the total linear mass times the average of $`R` over its linear
children under the normalized transition probabilities. Iterating gives
a lower bound by the terminal value weighted by the product of these
masses along a walk that lowers complexity by one at each step. Two losses occur: the terminal
bounds {bpref "v5:eq:H23"}[equation 5.1] and {bpref "v5:eq:H25"}[equation 5.3] lose a factor exponential in the
number of zero entries, and the averaging may have mass $`s<1` at states
with all degrees zero, again with a loss controlled by the number of zeros. It
therefore suffices to show that the walk rarely creates many zero entries.

At a nonterminal state choose any positive pivot if one exists;
otherwise choose a zero. Stop only at $`m=0` or $`g\le1`. Use the
linear model weights, divided by their mass $`s`, as transition
probabilities. For a positive pivot $`s=1`; at an all-zero state use
{bpref "v5:eq:H14"}[equation 4.13]--{bpref "v5:eq:H15"}[equation 4.14].

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* Each nonterminal step uses the normalized linear distribution and multiplies by its mass. Iterating to the initial complexity bounds the resulting terminal expectation by the starting ratio.
:::

:::proof "v5:claim:mass-weighted-terminal-expectation" (uses := "v5:claim:positive-pivot-probability-kernel, v5:def:comparison-state-and-terminal, v5:eq:H14, v5:eq:H9")

Discard only nonnegative separating terms and iterate the remaining true linear weights. At a positive pivot the linear mass is exactly one. Retain the actual all-zero mass instead of replacing it by one. Each walk stops in at most the initial complexity because every linear step reduces h.

:::

:::proposition "v5:eq:H27" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.zero_birth_death_comparison") (uses := "v5:def:comparison-state-and-terminal, v5:def:harmonic-transition-weights, v5:eq:H12")
%%%
source := { document := "paper-v5", spans := #[{ page := "29", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H27", citation := "5.5 — Zero-count birth/death comparison", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 176, endLine := 179 } }, { citation := "5.5 — Zero-count birth/death comparison", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 165, endLine := 184 } }] }
%%%

*5.5 — Zero-count birth/death comparison.*

For the specified normalized linear walk, p\_birth≤4p\_death/Z; exceptional degree-one mergers contribute to neither count.



$$`p_{\rm birth}\le4p_{\rm death}/Z\qquad(Z\ge1).`

The printed Z>=1 range concerns positive pivots. The following source paragraph extends the comparison to all-zero states with Z>=2. An all-zero singleton extension is not asserted by that paragraph.

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Printed equation5.5: positive pivot with Z>=1, or all-zero pivot with Z>=2. The old initialized all-zero singleton extension is unproved and is not claimed false. The added hcase records the actual source range; the old stronger type is not preserved or proved. The complete existing source association is proved; all ordinary numerical/source interfaces remain explicit. This supplies neither a concrete common DM/WP realization nor overall stage-one completion.
:::

:::proof "v5:eq:H27" (uses := "v5:eq:H14, v5:eq:H9")

Per kernel index there are at most two zero-containing handle pairs, each twice a zero-marking merger weight; the degree-one exceptional merger counts as neither birth nor death. At all-zero states normalize the same raw weights by s; the birth/death comparison is unchanged. For all-zero states the printed comparison is used only when Z>=2.

:::

:::proposition "v5:eq:H28" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.logarithmic_zero_barrier") (uses := "v5:def:comparison-state-and-terminal, v5:def:harmonic-transition-weights, v5:eq:H12")
%%%
source := { document := "paper-v5", spans := #[{ page := "30", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H28", citation := "5.6 — Finite-walk zero barrier event", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 193, endLine := 196 } }] }
%%%

*5.6 — Finite-walk zero barrier event.*

With probability at least 1/2, the full path zero count stays below the initial count plus C+C log(h\_initial+1).



$$`\max Z\le Z_{\rm initial}+C+C\log(h_{\rm initial}+1).`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Explicit universal C=28, every actual closed parameter and initial state, same original rank-bounded survival function. The complete existing source association is proved; all ordinary numerical/source interfaces remain explicit. This supplies neither a concrete common DM/WP realization nor overall stage-one completion.
:::

:::proof "v5:eq:H28" (uses := "v5:def:comparison-state-and-terminal, v5:eq:H27, v5:ext:optional-stopping")

For Z≥24 the 2^Z drift is nonpositive, with upward jumps at most two. Bounded excursion stopping gives probability≤2^(Zstart−M) of hitting M. There are at most h\_initial+1 excursions, allowing a finite union bound.

:::

:::proposition "v5:eq:H29" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.comparison_lower, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_comparison_lower") (uses := "v5:def:comparison-state-and-terminal, v5:def:harmonic-transition-weights, v5:eq:H12")
%%%
source := { document := "paper-v5", spans := #[{ page := "30", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H29", citation := "5.7 — Global lower harmonic comparison", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 210, endLine := 212 } }] }
%%%

*5.7 — Global lower harmonic comparison.*

R≥c exp(−C(Z0+log(h+1))log(h+1)), uniformly over all states and Y.



$$`R\ge c\exp\{-C(Z_0+\log(h+1))\log(h+1)\}.`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* The lower comparison uses the stated product of the zero-count correction and the logarithmic factors, uniformly over the allowed states.
:::

:::proof "v5:eq:H29" (uses := "v5:claim:mass-weighted-terminal-expectation, v5:eq:H14, v5:eq:H15, v5:eq:H28, v5:lem:terminal")

Relates the initial ratio to the genuine terminal value times the accumulated raw masses. On a probability≥1/2 event all zero counts stay below Z0+C+C log(h+1). The logarithmic defect of an all-zero mass is at most CZ/h. The lower mass bound permits that logarithmic estimate. The terminal lower bound loses only exp(−C terminal\_zero\_count).

:::

:::definition "v5:def:upper-pivot-choice" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.PivotChoice, WP.inactive, WP.zeros, WP.clippedWeight, WP.exists_pivot_choice") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H12, v5:eq:H30")
%%%
source := { document := "paper-v5", spans := #[{ page := "30", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Upper-comparison inactive count and pivot rule", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 227, endLine := 245 } }] }
%%%

*Upper-comparison inactive count and pivot rule.*

Count zero/one entries as inactive; choose an active pivot, else a one, else a zero. This is the precise rule used by weighted drift.



Call degrees zero or one inactive. Let $`\iota` be their number, $`Z_0`
the number of zeros, and $`R_{\rm act}` the number of degrees at least
two. Fix a sufficiently small constant $`c_*>0`, and set

$$`\phi(\iota)=\prod_{j=1}^\iota\max(1,c_*\sqrt j),\qquad
\mathcal W(\mathbf d)=4^{Z_0}\phi(\iota).`

 We call the truncation $`\max(1,\cdot)` clipping. Since
every factor is then at least one, $`\phi` is nondecreasing; this
monotonicity is essential when an inactive pivot splits into two active
degrees. Up to fixed multiplicative constants, $`\phi(\iota)` equals
$`c_*^\iota\sqrt{\iota!}`.

In the upper bound we choose the pivot as follows: an active entry when
one exists, an entry equal to one if no active entry exists, and a zero
only at an all-zero state. Again the walk stops only at terminal states.
The linear model weights $`p_{\rm child}` of a state are the weights
that appear when {bpref "v5:eq:H9"}[equation 4.8] is divided by the model; their mass is
given by {bpref "v5:eq:H13"}[equation 4.12]--{bpref "v5:eq:H15"}[equation 4.14], and may exceed one at an
all-zero state with one or two markings.

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:def:upper-pivot-choice"

Introduce exactly the displayed mathematical object and stated conventions; subsequent theorems, rather than this definition, establish its estimates and identifications.

:::

:::definition "v5:eq:H30" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.zeros, WP.inactive, WP.clippedWeight") (uses := "v5:def:comparison-state-and-terminal")
%%%
source := { document := "paper-v5", spans := #[{ page := "30", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H30", citation := "5.8 — Clipped inactive-degree weight", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 229, endLine := 233 } }] }
%%%

*5.8 — Clipped inactive-degree weight.*

Define phi(iota)=Π\_(j≤iota)max(1,c\*√j) and scriptW=4^Z0 phi(iota); clipping is essential.



$$`\phi(\iota)=\prod_{j=1}^\iota\max(1,c_*\sqrt j),\qquad
\mathcal W(\mathbf d)=4^{Z_0}\phi(\iota).`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:H30"

Introduce exactly the displayed mathematical object and stated conventions; subsequent theorems, rather than this definition, establish its estimates and identifications.

:::

:::lemma_ "v5:lem:weighted-linear" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.weighted_linear_bound") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H12, v5:eq:H30, v5:eq:H31")
%%%
source := { document := "paper-v5", spans := #[{ page := "30", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:weighted-linear", citation := "5.4 — Weighted linear terms", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 247, endLine := 255 } }] }
%%%

*5.4 — Weighted linear terms.*

The actual three-case pivot rule and clipped weight yield both the S0/h and h^-1/2 bounds.



If $`c_*` is sufficiently small, then at every nonterminal state

$$`\sum_{\rm linear}p_{\rm child}
\frac{\mathcal W_{\rm child}}{\mathcal W}
\le1+CS_0/h\le1+Ch^{-1/2}.`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:lem:weighted-linear" (uses := "v5:eq:H31")

The complete three-pivot calculation proves both stated inequalities.

:::

:::proposition "v5:eq:H31" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.weighted_linear_bound") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H12, v5:eq:H30")
%%%
source := { document := "paper-v5", spans := #[{ page := "30", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H31", citation := "5.9 — Weighted linear drift bound", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 249, endLine := 254 } }] }
%%%

*5.9 — Weighted linear drift bound.*

Under the actual pivot rule and small fixed c\*, the weighted linear mass is ≤1+C S0/h≤1+C/√h.



$$`\sum_{\rm linear}p_{\rm child}
\frac{\mathcal W_{\rm child}}{\mathcal W}
\le1+CS_0/h\le1+Ch^{-1/2}.`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:H31" (uses := "v5:def:upper-pivot-choice, v5:eq:H14, v5:eq:H22, v5:eq:H30, v5:eq:H9")

Treat active, degree-one and all-zero pivots with their actual admissibility rules. Clipping prevents inactive-pivot splits into active children from increasing the inactive weight. At most four inactive-containing node pairs per kernel index compete with favorable inactive mergers. At an all-zero state the only excess mass is O(1/h) when n=1,2. The weighted drift first gives 1+CS0/h, then 1+C/sqrt(h).

:::

:::lemma_ "v5:lem:weighted-separating" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.weighted_separating_bound") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H12, v5:eq:H30")
%%%
source := { document := "paper-v5", spans := #[{ page := "31", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:weighted-separating", citation := "5.5 — Weighted separating terms", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 309, endLine := 319 } }] }
%%%

*5.5 — Weighted separating terms.*

The sum is the entire ordered separating mass with eta=1/12, uniform in all valid node degree supports.



Let $`\eta=1/12`. At every nonterminal state,

$$`\sum_{\rm separating}\frac{\theta_\ell}{2}\,
 \frac{\mathcal M_1\mathcal M_2}{\mathcal M}\,
 \frac{\mathcal W_1\mathcal W_2}{\mathcal W}\,
 \mathrm e^{\eta\min(h_1,h_2)}
 \le CS_0h^{-3/2}(1+\iota)\le Ch^{-1/2},`

where the sum runs over all separating terms of {bpref "v5:eq:H9"}[equation 4.8].

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:lem:weighted-separating" (uses := "v5:eq:H39")

This is the full ordered separating mass including the exponential factor, not a bound for one chosen split.

:::

:::proposition "v5:eq:H32" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.active_dimension_bound") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H30")
%%%
source := { document := "paper-v5", spans := #[{ page := "31", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H32", citation := "5.10 — Dimension restriction on active labels", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 322, endLine := 325 } }] }
%%%

*5.10 — Dimension restriction on active labels.*

Validity implies 4Ract+n≤3h and Ract≤3h/5.



$$`4R_{\rm act}+n\le3h,\qquad R_{\rm act}\le3h/5.`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:H32" (uses := "v5:def:amplitude-state")

Each active degree contributes at least two and the total degree is at most the dimension.

:::

:::proposition "v5:eq:H33" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.inactive_split_weight_sqrt") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H30")
%%%
source := { document := "paper-v5", spans := #[{ page := "31", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H33", citation := "5.11 — Inactive-label split weight bound", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 330, endLine := 334 } }] }
%%%

*5.11 — Inactive-label split weight bound.*

The ratio of clipped child weights is ≤C√((s+2)h)/√choose(iota\*,u), uniformly in valid node degrees.



$$`\frac{\mathcal W_1\mathcal W_2}{\mathcal W}
\le C\frac{\sqrt{(s+2)h}}{\sqrt{\binom{\iota_*}u}}.`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* The clipped ratio keeps the inactive binomial denominator, both degree tests and the square root of the first label count plus two times the parent complexity.
:::

:::proof "v5:eq:H33" (uses := "v5:eq:H30")

Compare clipped phi with c\_\*^iota sqrt(iota!) and allow at most one new inactive degree in each child.

:::

:::proposition "v5:eq:H34" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.gamma_split_binomial_complexity") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H30")
%%%
source := { document := "paper-v5", spans := #[{ page := "32", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H34", citation := "5.12 — Exact separating Gamma normalization", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 346, endLine := 350 } }] }
%%%

*5.12 — Exact separating Gamma normalization.*

For h1+h2=h−1 and k=h1−1, the Gamma quotient equals the displayed inverse binomial factor.



$$`\frac{\Gamma(h_1)\Gamma(h_2)}{\Gamma(h)}
=\frac1{(h-1)(h-2)\binom{h'}k}.`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:H34" (uses := "v5:ext:gamma-integer")

Use only the exact positive-integer Gamma factorial identity to obtain the inverse binomial factor, with no Stirling remainder.

:::

:::proposition "v5:eq:H35" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.weightedLabelSum, WP.weightedLabelSum_bound") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H30")
%%%
source := { document := "paper-v5", spans := #[{ page := "32", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H35", citation := "5.13 — Cauchy-Schwarz label convolution", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 354, endLine := 359 } }] }
%%%

*5.13 — Cauchy-Schwarz label convolution.*

Vandermonde and Cauchy-Schwarz bound the label sum Lambda\_s by the displayed square roots.



$$`\Lambda_s\le
\binom{\iota_*+R_*}s^{1/2}
\left(\sum_{j\le s}\binom{R_*}j\right)^{1/2}.`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:H35"

Apply finite Cauchy–Schwarz to the inactive/active label allocation sum and Vandermonde to the first squared factor; the displayed two square-root sums retain all allowed label ranges.

:::

:::proposition "v5:eq:H36" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.active_label_entropy_sqrt") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H30")
%%%
source := { document := "paper-v5", spans := #[{ page := "32", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H36", citation := "5.14 — Entropy suppression of active label allocations", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 363, endLine := 368 } }] }
%%%

*5.14 — Entropy suppression of active label allocations.*

For positive smaller genus and s≤k, the ratio of Lambda\_s to choose(h′,k) is ≤C√(k+1)e^(−k/6).



$$`\frac{\Lambda_s}{\binom{h'}k}
\le C\sqrt{k+1}\,\xi ^{k-s}(1+\xi )^{-h'/6}
\le C\sqrt{k+1}\mathrm{e}^{-k/6}.`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* The active-label sum is normalized by the full binomial count. Both the tilted estimate and the exponential estimate use the same constant throughout the allowed range.
:::

:::proof "v5:eq:H36" (uses := "v5:eq:H32, v5:eq:H35, v5:ext:stirling")

For positive smaller genus s≤k, the unused (1+xi)^(−h′/6) supplies exp(−k/6). For genus zero, the node dimension forces at least two inactive labels; extract them and apply the same bound with s−2=k.

:::

:::proposition "v5:eq:H37" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.complete_separating_gamma_envelope") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H30")
%%%
source := { document := "paper-v5", spans := #[{ page := "32", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H37", citation := "5.15 — Genus and label weighted splitting envelope", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 381, endLine := 388 } }] }
%%%

*5.15 — Genus and label weighted splitting envelope.*

With eta=1/12 the complete genus/label envelope is ≤C h^-3/2(1+iota), uniformly in valid node degrees.



$$`\sum_{\rm genus/label\ splits}
\frac{\Gamma(h_1)\Gamma(h_2)}{\Gamma(h)}
\sup_{\rm valid\ node\ degrees}
\frac{\mathcal W_1\mathcal W_2}{\mathcal W}
\mathrm{e}^{\eta\min(h_1,h_2)}
\le C h^{-3/2}(1+\iota).`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* The ordered splits include the genus sum and all labelled subsets. The stable terms have the exponential minimum-complexity weight and the full inactive count over complexity to the power three halves.
:::

:::proof "v5:eq:H37" (uses := "v5:eq:H33, v5:eq:H34, v5:eq:H35, v5:eq:H36")

Supplies the node-degree-independent weighted label envelope. Separating Gamma factors cost inverse (h−1)(h−2) choose(h−3,k). Entropy suppression absorbs polynomial genus choices and exp(eta hsmall) for eta=1/12. The shifted genus-zero label sum is bounded in exactly the same way.

:::

:::proposition "v5:eq:H38" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.separating_model_mass_exact") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H12, v5:eq:H30")
%%%
source := { document := "paper-v5", spans := #[{ page := "32", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H38", citation := "5.16 — Exact separating model mass", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 392, endLine := 398 } }] }
%%%

*5.16 — Exact separating model mass.*

The model product ratio has exact theta/6, Gamma quotient and A\_m1 A\_m2/A\_m factors.



$$`\frac{\theta_\ell}{2}\frac{\mathcal M_1\mathcal M_2}{\mathcal M}
=\frac{\theta_\ell}{6}
\frac{\Gamma(h_1)\Gamma(h_2)}{\Gamma(h)}
\frac{A_{m_1}(h_1)A_{m_2}(h_2)}{A_m(h)}.`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* The exact stable split identity retains the gamma quotient, child deficits and the two harmonic coefficients at the same parameter.
:::

:::proof "v5:eq:H38" (uses := "v5:eq:H12")

Multiply the two model factors and divide by their parent; h1+h2=h−1 gives exactly theta/6.

:::

:::proposition "v5:eq:H39" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.weightedSeparating_mass_bound, WP.weighted_separating_bound") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H12, v5:eq:H30")
%%%
source := { document := "paper-v5", spans := #[{ page := "33", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H39", citation := "5.17 — Complete weighted separating mass", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 406, endLine := 409 } }] }
%%%

*5.17 — Complete weighted separating mass.*

After true node coefficient convolution, the entire exponentially weighted separating mass is ≤C S0 h^-3/2(1+iota)≤C/√h.



$$`CS_0h^{-3/2}(1+\iota)=O(h^{-1/2}).`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:H39" (uses := "v5:def:harmonic-transition-weights, v5:eq:H22, v5:eq:H37, v5:eq:H38")

Apply its node-independent envelope before summing coefficients. The exact model mass reduces the node-degree sum to A\_m1(h1)A\_m2(h2)/A\_m(h). Full positive coefficient convolution produces S0 after summing ell. Together with iota≤n≤L, it gives the uniform O(h^−1/2) bound in both L regimes.

:::

:::lemma_ "v5:lem:upper" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.comparison_upper, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_comparison_upper") (uses := "v5:def:comparison-state-and-terminal, v5:def:weighted-record-maxima, v5:eq:H12, v5:eq:H30")
%%%
source := { document := "paper-v5", spans := #[{ page := "33", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:upper", citation := "5.6 — Upper bound", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 416, endLine := 419 } }] }
%%%

*5.6 — Upper bound.*

The global bound retains the clipped weight; the fixed-n proposition follows only after bounding it by a constant depending on n.



There is a constant $`C` such that $`R\le C\mathcal W\mathrm e^{C\sqrt h}`
at every state.

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* The upper comparison is uniform for sufficiently small positive clipping constants and includes the original weight and square-root exponential factor.
:::

:::proof "v5:lem:upper" (uses := "v5:eq:H41")

The quantitative record envelope is exactly R≤C W exp(Csqrt(h)).

:::

:::proposition "v5:claim:terminal-weighted-upper-bound" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.terminal_weighted_ratio_bounded, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_terminal_weighted, WP.terminal_log_weight_lower") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H12, v5:eq:H30")
%%%
source := { document := "paper-v5", spans := #[{ page := "33", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Uniform weighted terminal upper bound", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 430, endLine := 434 } }] }
%%%

*Uniform weighted terminal upper bound.*

At m=0, the zero-count bound is absorbed by 4^Z phi(iota); at g≤1 the lower bound iota≥n/2 makes log W grow at least n log n/4−O(n), absorbing the crude exponential bound.



At $`m=0`, {bpref "v5:eq:H23"}[equation 5.1] and {bpref "v5:eq:H30"}[equation 5.8] give $`R/\mathcal W\le C`. At $`g\le1`,
one has $`D\le n`, so $`R_{\rm act}\le n/2` and $`\iota\ge n/2`. Thus
$`\log\mathcal W\ge(n/4)\log n-O(n)`, which dominates {bpref "v5:eq:H26"}[equation 5.4], since
$`h=n+O(1)`. Hence $`R/\mathcal W` is bounded at every terminal state.

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* The terminal weighted ratio is bounded. At genus at most one, at least half the marks are inactive and the log weight has lower bound n log(n)/4 minus a fixed multiple of n.
:::

:::proof "v5:claim:terminal-weighted-upper-bound" (uses := "v5:eq:H23, v5:eq:H26, v5:eq:H30")

At m=0 the 2^Z pure-psi upper bound is absorbed by 4^Z. At g≤1 the global exp(Ch) estimate is absorbed by the factorial inactive weight. iota≥n/2 gives log W≥n log n/4−O(n).

:::

:::definition "v5:def:weighted-record-maxima" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.clippedComplexityMaximum, WP.clippedComplexityMaximum_attained, WP.clippedComplexityMaximum_bound") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H12, v5:eq:H30")
%%%
source := { document := "paper-v5", spans := #[{ page := "33", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Compact-state weighted record maxima", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 435, endLine := 446 } }] }
%%%

*Compact-state weighted record maxima.*

M\_h is the maximum over all valid states and closed Y of R/scriptW; its existence uses a finite tuple set and compact parameter domain.



Let

$$`M_h=\max_{\substack{Y\in[0,y_0]\\\text{valid states of complexity }h}}
\frac{R}{\mathcal W}.`

 The maximum exists: the tuple set is finite and the normalized
parameter interval is compact. Equation {bpref "v5:eq:H26"}[equation 5.4] gives
$`\gamma=\limsup h^{-1}\log M_h<\infty`. Suppose $`\gamma>0`, and
choose $`0<\gamma'<\gamma`, $`\delta>0`, so close that
$`\gamma+\delta-\gamma'<\eta` from {bpref "v5:eq:H37"}[equation 5.15]. Call $`h` a record for a sequence $`a_h` if $`a_h>a_j` for all $`j<h`. There are arbitrarily large
records of $`M_h\mathrm{e}^{-\gamma'h}`, and their maximizing states are
nonterminal. At such a record, \\\[
M\_j/M\_h\\le \\mathrm\{e\}^\{-\\gamma'(h-j)\}\\quad(j<h),\\qquad
M\_j\\le C\_\\delta \\mathrm\{e\}^\{(\\gamma+\\delta)j\}.

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Under the explicit numerical PsiTheory P, the specified finite intersection/amplitude model is used. Actual common DM/WP realization and identification remain separate and blocked; no realization follows from declaring P.
:::

:::proof "v5:def:weighted-record-maxima"

Introduce exactly the displayed mathematical object and stated conventions; subsequent theorems, rather than this definition, establish its estimates and identifications.

:::

:::proposition "v5:eq:H40" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.no_exponential_record_growth, WP.V5.Task2.Foundations.actual_no_exponential_record_growth") (uses := "v5:def:comparison-state-and-terminal, v5:def:weighted-record-maxima, v5:eq:H12, v5:eq:H30")
%%%
source := { document := "paper-v5", spans := #[{ page := "33", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H40", citation := "5.18 — Exclusion of exponential record growth", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 454, endLine := 457 } }] }
%%%

*5.18 — Exclusion of exponential record growth.*

For the actual compact-state maximum M\_h, limsup h^-1 log M\_h≤0.



$$`\limsup h^{-1}\log M_h\le0.`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* The record maximum uses the original clipping and the limsup of its logarithm divided by complexity. One positive threshold works for every smaller positive cutoff.
:::

:::proof "v5:eq:H40" (uses := "v5:claim:terminal-weighted-upper-bound, v5:def:weighted-record-maxima, v5:eq:H26, v5:lem:weighted-linear, v5:lem:weighted-separating")

The actual maximum exists by the finite state set and compact Y interval. Gives finite exponential limsup. Large exponential record states are nonterminal. The linear record contribution tends to exp(−gamma′)<1. The exponential hsmall weight absorbs the global smaller-child envelope, making the separating term o(1).

:::

:::proposition "v5:eq:H41" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.comparison_upper, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_weighted_upper, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_comparison_upper") (uses := "v5:def:comparison-state-and-terminal, v5:def:weighted-record-maxima, v5:eq:H12, v5:eq:H30")
%%%
source := { document := "paper-v5", spans := #[{ page := "33", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H41", citation := "5.19 — Square-root record envelope", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 473, endLine := 476 } }] }
%%%

*5.19 — Square-root record envelope.*

The actual ratio divided by the clipped weight is bounded by C exp(C√h).



$$`R/\mathcal W\le C \mathrm{e}^{C\sqrt h},`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* The weighted estimate holds on the full small positive clipping interval with the genuine normalized ratio.
:::

:::proof "v5:eq:H41" (uses := "v5:claim:terminal-weighted-upper-bound, v5:eq:H40, v5:lem:weighted-linear, v5:lem:weighted-separating")

Supplies M\_j≤C\_delta exp(delta j) with delta<eta. The linear weighted record loss is A/\[2sqrt(h)\] against O(1/sqrt(h)) drift. Its exponential small-child control bounds all separating record contributions by C′/sqrt(h), independently of A. Unbounded record states cannot be terminal.

:::

:::proposition "v5:eq:H42" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.harmonic_comparison, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_harmonic_comparison") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H12")
%%%
source := { document := "paper-v5", spans := #[{ page := "34", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H42", citation := "5.20 — Fixed-marking harmonic comparison", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 484, endLine := 489 } }] }
%%%

*5.20 — Fixed-marking harmonic comparison.*

For each fixed n≥1 the logarithmic comparison has lower error −C\_n log²(h+1) and upper error C\_n√h, uniformly in Y and every valid tuple.



$$`-C_n\log^2(h+1)\le
\log\frac{\mathcal U_{g,n}(\mathbf d;Y)}
 {3^h\Gamma(h)4^{-g}[z^m]\bar H_Y(z)^{-h}}
\le C_n\sqrt h,`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* For each fixed positive number of marks one constant controls both logarithmic inequalities on the whole admissible domain.
:::

:::proof "v5:eq:H42" (uses := "v5:lem:lower, v5:lem:upper")

For fixed n, Z0≤n turns the lower error into −C\_n log²(h+1). For fixed n, W≤4^n phi(n) is uniformly bounded, leaving C\_n sqrt(h).

:::

:::proposition "v5:eq:H43" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.wpHarmonicModel, WP.V5.Task2.Foundations.wp_harmonic_model_scaling") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H12")
%%%
source := { document := "paper-v5", spans := #[{ page := "34", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H43", citation := "5.21 — WP bracket harmonic model at Y=0", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 505, endLine := 510 } }] }
%%%

*5.21 — WP bracket harmonic model at Y=0.*

Undo the exact a=1,r=π²/2 scaling in the harmonic model.



$$`M^{\rm WP}_{g,n}(\mathbf d)
=4^D3^h\Gamma(h)4^{-g}(2\pi^2)^m
 [z^m]H_0(z)^{-h}.`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* The harmonic coefficient model uses the exact gamma, powers of four and deficit normalization. The second identity verifies the scaling for every stable valid tuple.
:::

:::proof "v5:eq:H43" (uses := "v5:eq:H12, v5:eq:H5, v5:eq:H7")

At Y=0 identify the actual geometric bracket. a=1,r=pi²/2 converts the geometric scaling to U=b/4^N. Undo that same scaling in the harmonic model.

:::

:::proposition "v5:eq:H44" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.one_boundary_bracket_comparison, WP.V5.Task2.Foundations.joint_one_boundary_bracket_comparison") (uses := "v5:def:comparison-state-and-terminal, v5:eq:H12")
%%%
source := { document := "paper-v5", spans := #[{ page := "34", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:H44", citation := "5.22 — Uniform one-boundary bracket comparison", text := some { path := "source/arxiv-v5/05-comparison.tex", startLine := 511, endLine := 519 } }] }
%%%

*5.22 — Uniform one-boundary bracket comparison.*

For every 0≤k≤3g−2 the actual bracket/model ratio lies between exp(−C log²(g+1)) and exp(C√g).



$$`\mathrm{e}^{-C\log^2(g+1)}
\le
\frac{[\tau_k]_{g,1}}
 {4^k3^{2g-1}\Gamma(2g-1)4^{-g}(2\pi^2)^{3g-2-k}
 [z^{3g-2-k}]H_0(z)^{-(2g-1)}}
\le \mathrm{e}^{C\sqrt g},`

*Parameters and scope.* The state, closed parameter, zero/inactive counts, node degrees, smaller child complexities and clipped weight are exactly those stated.

*Formalization boundary.* The actual one-boundary bracket has both exponential comparisons with the same model and constants uniformly through the maximum degree.
:::

:::proof "v5:eq:H44" (uses := "v5:eq:H42, v5:eq:H43")

Specialize the uniform harmonic comparison to n=1,Y=0. Use the exact unscaled WP model, preserving every power of 4 and 2pi².

:::

:::lemma_ "v5:lem:primitive-bounds" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.primitive_bounds, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_primitive_bounds, WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.joint_pure_normalization") (uses := "v5:def:stable, v5:eq:H4")
%%%
source := { document := "paper-v5", spans := #[{ page := "113", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:primitive-bounds", citation := "C.1 — lem:primitive-bounds", text := some { path := "source/arxiv-v5/appB-primitive-bounds.tex", startLine := 22, endLine := 28 } }] }
%%%

*C.1 — lem:primitive-bounds.*

For g≥1, positive degrees and top dimension, the normalized pure-psi intersection lies between 1/6 and 1.



For $`g\ge1` and positive integers $`d_1,\ldots,d_n` with
$`\sum d_i=3g-3+n`, the normalization in {bpref "v5:eq:H4"}[equation 4.3] satisfies

$$`\frac16\le C_g(d_1,\ldots,d_n)\le1.`

*Parameters and scope.* g≥1,n≥1, top-dimensional nonnegative tuples d; the final lemma requires all d\_i>0. h is complexity; h1,h2 are child complexities with h1+h2=h−1; all subset allocations and node degrees retain their exact source ranges.

*Formalization boundary.* The actual pure intersection gives the stated two-sided bounds on positive top-degree tuples at positive genus.
:::

:::proof "v5:lem:primitive-bounds" (uses := "v5:claim:primitive-low-complexity-bases, v5:claim:primitive-lower-induction, v5:claim:primitive-upper-induction")

The published multi-point GYZ theorem is background only: the paper proves these coarse bounds from ordinary identities plus one-/two-point inputs. Smaller-complexity induction hypotheses are not global dependencies on the final lemma itself.

:::

:::proposition "v5:eq:primitive-string" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.primitive_string_dilaton, WP.V5.Task2.Foundations.joint_primitive_string_dilaton") (uses := "v5:def:stable, v5:eq:H4")
%%%
source := { document := "paper-v5", spans := #[{ page := "113", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:primitive-string", citation := "C.1 — Normalized pure-psi string and dilaton", text := some { path := "source/arxiv-v5/appB-primitive-bounds.tex", startLine := 33, endLine := 38 } }] }
%%%

*C.1 — Normalized pure-psi string and dilaton.*

Use exact normalized string weights and C(1,d)=C(d), except the separately retained genus-one terminal base.



$$`C(0,\mathbf d)=\sum_{d_j>0}\frac{2d_j+1}{3(Z-1)}
                    C(\mathbf d-\mathbf e_j),\qquad
 C(1,\mathbf d)=C(\mathbf d),`

*Parameters and scope.* g≥1,n≥1, top-dimensional nonnegative tuples d; the final lemma requires all d\_i>0. h is complexity; h1,h2 are child complexities with h1+h2=h−1; all subset allocations and node degrees retain their exact source ranges.

*Formalization boundary.* The string sum decrements every positive entry with the exact complexity denominator. The dilaton equality and the exceptional one-point value are included.
:::

:::proof "v5:eq:primitive-string" (uses := "v5:eq:H4, v5:ext:dvv")

Rescale ordinary string and dilaton by H4, retaining the terminal (g,n)=(1,1) base. Cancels the Gamma and odd-factorial normalization exactly.

:::

:::proposition "v5:eq:primitive-dvv" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.primitiveDvvRHS, WP.signedPureC_dvv, WP.actual_signedPureC_dvv") (uses := "v5:def:stable, v5:eq:H4")
%%%
source := { document := "paper-v5", spans := #[{ page := "114", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:primitive-dvv", citation := "C.2 — Normalized pure-psi DVV equation", text := some { path := "source/arxiv-v5/appB-primitive-bounds.tex", startLine := 41, endLine := 50 } }] }
%%%

*C.2 — Normalized pure-psi DVV equation.*

For a pivot≥2, exact merger, handle and separating Gamma weights apply only to stable dimension-compatible children; the two linear weight totals sum to one.



$$`\begin{aligned}

 C(\mathbf d)&=\sum_{j=2}^n\frac{2d_j+1}{3(h-1)}
 C(d_2,\ldots,d_j+d_1-1,\ldots,d_n)\\
 &\quad+\frac{2}{3(h-1)}\sum_{a+b=d_1-2}
 C_{g-1}(a,b,d_2,\ldots,d_n)\\
 &\quad+\sum_{\substack{a+b=d_1-2\\I\sqcup J=\{2,\ldots,n\}}}
 \frac{\Gamma(h_1)\Gamma(h_2)}{6\Gamma(h)}
 C(a,\mathbf d_I)C(b,\mathbf d_J).


\end{aligned}`

*Parameters and scope.* g≥1,n≥1, top-dimensional nonnegative tuples d; the final lemma requires all d\_i>0. h is complexity; h1,h2 are child complexities with h1+h2=h−1; all subset allocations and node degrees retain their exact source ranges.

*Formalization boundary.* The signed DVV identity uses the normalized merger, handle and separating sums of the registered right-hand side. The handle indices run to the pivot minus two. The application fixes the intersection theory to the joint WP construction.
:::

:::proof "v5:eq:primitive-dvv" (uses := "v5:eq:H4, v5:ext:dvv")

Rescale the actual DVV merger, handle and ordered split terms. Gamma(h−1)/Gamma(h) and 4^g give the displayed 1/\[3(h−1)\] and 2/\[3(h−1)\] factors.

:::

:::proposition "v5:claim:primitive-lower-induction" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.signedPrimitive_lower_aux, WP.pureC_primitive_lower, WP.actual_signedPrimitive_lower_aux, WP.actual_pureC_primitive_lower") (uses := "v5:def:stable, v5:eq:H4")
%%%
source := { document := "paper-v5", spans := #[{ page := "114", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Primitive lower induction with at most two zeros", text := some { path := "source/arxiv-v5/appB-primitive-bounds.tex", startLine := 64, endLine := 73 } }] }
%%%

*Primitive lower induction with at most two zeros.*

Normalized string weights≥1 and positive DVV linear mass preserve the lower bound 1/6 through all lower-complexity children.



The lower bound.
We prove the same lower bound for positive-genus tuples with at most two
zero entries, by induction on complexity. For a tuple with $`z\in\{1,2\}`
zeros, the total string weight is $`(3h-z)/(3h-3)\ge1`.
String lowers complexity without increasing the number of zeros.
For a positive tuple, remove the ones by dilaton. Unless the tuple
reduces to the genus-one base, its genus is at least two. Its merger
children are positive and its handle children have positive genus and
at most two zeros. Dropping the nonnegative separating terms in
{bpref "v5:eq:primitive-dvv"}[equation C.2] therefore proves the lower bound.

*Parameters and scope.* g≥1,n≥1, top-dimensional nonnegative tuples d; the final lemma requires all d\_i>0. h is complexity; h1,h2 are child complexities with h1+h2=h−1; all subset allocations and node degrees retain their exact source ranges.

*Formalization boundary.* The signed induction permits two zeros and works at each fixed complexity. Its positive natural-degree specialization gives the lower bound of one sixth. The application fixes the intersection theory to the joint WP construction.
:::

:::proof "v5:claim:primitive-lower-induction" (uses := "v5:eq:primitive-dvv, v5:eq:primitive-string, v5:ext:dvv")

Remove ones and at most two zeros; the string coefficient sum is at least one. Drop the nonnegative separating terms; the linear weights sum to one and children stay in the induction domain. The genus-one terminal base is exactly 1/6 after H4 normalization.

:::

:::proposition "v5:claim:primitive-scalar-majorant" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.primitiveMajorant, WP.primitiveMajorant_monotone, WP.primitiveMajorant_increment, WP.primitiveMajorant_one_zero") (uses := "v5:def:stable, v5:eq:H4")
%%%
source := { document := "paper-v5", spans := #[{ page := "114", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Scalar positive-tuple upper majorant", text := some { path := "source/arxiv-v5/appB-primitive-bounds.tex", startLine := 75, endLine := 92 } }] }
%%%

*Scalar positive-tuple upper majorant.*

F(h)=1/3 for h≤7 and 1−4/(h−1) for h≥7 is nondecreasing; its increment absorbs the separating error and controls one-zero children.



The upper majorant and zero entries.
Define the nondecreasing function

$$`F(h)=\begin{cases}1/3,&1\le h\le7,\\
                   1-4/(h-1),&h\ge7.
       \end{cases}`

We will prove $`C(\mathbf d)\le F(h)` for positive tuples.
Its increment for $`h\ge8` is $`4/((h-1)(h-2))`.
The corresponding bound for a tuple with one zero is $`C\le1`:
remove all ones, and let $`Z` be the remaining complexity. String bounds
the result by

$$`\left(1+\frac{2}{3(Z-1)}\right)F(Z-1).`

For $`Z\le8` this is at most $`5/9`; for $`Z\ge9`, substitution of
$`F(Z-1)=1-4/(Z-2)` gives a bound below one. This observation uses only
positive tuples of smaller complexity and so is available in the induction.

*Parameters and scope.* g≥1,n≥1, top-dimensional nonnegative tuples d; the final lemma requires all d\_i>0. h is complexity; h1,h2 are child complexities with h1+h2=h−1; all subset allocations and node degrees retain their exact source ranges.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:claim:primitive-scalar-majorant" (uses := "v5:eq:primitive-string")

The one-zero string weight is at most 1+2/\[3(Z−1)\], controlled by the explicit F(Z−1).

:::

:::proposition "v5:claim:primitive-separating-weight" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.primitiveSeparatingWeight, WP.primitiveSeparatingWeight_formula, WP.primitiveSeparatingWeight_bound, WP.primitiveSeparating_bound, WP.actual_primitiveSeparating_bound") (uses := "v5:def:stable, v5:eq:H4")
%%%
source := { document := "paper-v5", spans := #[{ page := "114", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Primitive separating weight estimate", text := some { path := "source/arxiv-v5/appB-primitive-bounds.tex", startLine := 94, endLine := 122 } }] }
%%%

*Primitive separating weight estimate.*

For all entries≥2, positive child genera and label/binomial bounds give total normalized separating weight ≤2/((h−1)(h−2)).



The separating contribution.
Suppose all $`d_i\ge2`. Both separating genera are positive by dimension.
For a fixed subset $`I` of size $`m` and genus $`g_1`, the degree $`a` is
determined. The total separating weight is thus at most

$$`\sum_{m=0}^{n-1}\binom{n-1}{m}
 \sum_{\substack{g_1+g_2=g\\g_1,g_2\ge1}}
 \frac{(2g_1+m-2)!(2g_2+n-m-3)!}{6(h-1)!}.`

As in \[GYZ; Lemma 3\], the terms with at least one genus equal to
one, allowing double counting, are bounded by

$$`\frac{1}{3(h-1)(h-2)}
 \sum_{m=0}^{n-1}\prod_{j=1}^m\frac{n-j}{h-2-j}
 \le\frac{3}{2(h-1)(h-2)}.`

Indeed $`n\le3h/5` and $`n\le h-2`. The terms with $`m\le2` are at most
one, and for $`m\ge3` each factor with $`j\ge3` is at most $`3/5`, so
the sum is at most $`1+1+\sum_{m\ge2}(3/5)^{m-2}=9/2`.
For $`g_1,g_2\ge2`, the inequality
$`\binom ab\binom cd\le\binom{a+c}{b+d}` gives the bound

$$`\frac{n(g-3)}{6(h-1)(h-2)\binom{2g-4}{2}}
 \le\frac{3}{8(h-1)(h-2)}.`

This part vanishes for $`g\le3`; otherwise use $`n\le3g-3`.
The total weight is therefore at most $`2/((h-1)(h-2))`.
Each factor is positive or has one zero, so the same bound applies to
the full separating contribution once the smaller-complexity bounds hold.

*Parameters and scope.* g≥1,n≥1, top-dimensional nonnegative tuples d; the final lemma requires all d\_i>0. h is complexity; h1,h2 are child complexities with h1+h2=h−1; all subset allocations and node degrees retain their exact source ranges.

*Formalization boundary.* The separating sum uses every split of the remaining labels. The smaller-complexity bound is the induction hypothesis discharged by the upper induction. The total is at most two divided by the product of the two preceding complexities. The application fixes the intersection theory to the joint WP construction.
:::

:::proof "v5:claim:primitive-separating-weight" (uses := "v5:eq:primitive-dvv")

Use all degrees≥2 to force positive child genera and n≤3h/5. Sum label binomials; terms with a genus-one child contribute at most 3/\[2(h−1)(h−2)\], the remaining positive genera at most 3/\[8(h−1)(h−2)\]. Apply only smaller-complexity positive/one-zero bounds to the factors.

:::

:::proposition "v5:claim:primitive-low-complexity-bases" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.primitive_initial_upper, WP.pureC_genus_two_four, WP.pureC_genus_two_two_three, WP.pureC_genus_two_two_two_two, WP.pureC_genus_three_two_two_five, WP.pureC_genus_three_two_three_four, WP.pureC_genus_three_three_three_three, WP.pointEdge_formula, WP.pointEdge_step, WP.V5.Task2.Foundations.primitive_point_edge_initial_data, WP.joint_primitive_initial_upper, WP.joint_pureC_genus_two_four, WP.joint_pureC_genus_two_two_three, WP.joint_pureC_genus_two_two_two_two, WP.joint_pureC_genus_three_two_two_five, WP.joint_pureC_genus_three_two_three_four, WP.joint_pureC_genus_three_three_three_three, WP.joint_pointEdge_formula, WP.joint_pointEdge_step, WP.V5.Task2.Foundations.joint_primitive_point_edge_initial_data") (uses := "v5:def:stable, v5:eq:H4")
%%%
source := { document := "paper-v5", spans := #[{ page := "115", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Explicit low-complexity intersection bases", text := some { path := "source/arxiv-v5/appB-primitive-bounds.tex", startLine := 124, endLine := 167 } }] }
%%%

*Explicit low-complexity intersection bases.*

Classical one-/two-point input plus exact string/DVV computes the listed genus-one/two values and bounds all positive cores of complexity≤7.



Initial cases.
Put $`a_g=C_g(3g-2)` and $`b_g=C_g(0,3g-1)`.
The one-point formula and the two-point bound of \[DGZZ\], quoted
in \[DGZZBounds; equation (6)\], give

$$`C_g(d_1,d_2)\le b_g=\frac{6g-1}{6g-3}a_g<\frac1\pi<\frac8{25}.`

For completeness, $`b_{g+1}/b_g=(6g+5)(6g+1)(6g-3)/
(108g(g+1)(2g-1))>1`, and Stirling's formula gives $`b_g\to1/\pi`.
All positive genus-two tuples reduce by dilaton to $`(4)`, $`(2,3)` or
$`(2,2,2)`. String gives

$$`C_1(0,2)=\frac5{18},\quad C_1(0,0,3)=\frac{35}{108},\quad
 C_1(0,0,2,2)=\frac{25}{81}.`

Using these values in {bpref "v5:eq:primitive-dvv"}[equation C.2] yields

$$`C_2(4)=\frac{35}{144},\quad C_2(2,3)=\frac{1015}{3888},\quad
 C_2(2,2,2)=\frac{175}{648}<\frac3{11}.`

The other two values are also below $`3/11`. Hence a genus-two tuple
with one zero is at most $`(11/9)(3/11)=1/3` after removing ones;
its remaining complexity is at least four. The genus-one one-zero
case reduces to $`(0,2)` and has the same bound.

For $`h\le7`, the only additional positive cores with at least three
markings are the genus-three tuples $`(2,2,5)`, $`(2,3,4)` and $`(3,3,3)`.
For the first two, two string steps bound the handle term by
$`(16/15)(11/9)(3/11)=16/45`. Each separating factor has genus one
or two and is at most $`1/3`; the separating contribution is therefore at
most the general separating weight bound $`2/((h-1)(h-2))=2/30` at
$`h=7`, multiplied by the bound $`1/3` for each of the two factors, that
is, by $`1/9`. Thus

$$`C\le\frac89\frac8{25}+\frac19\frac{16}{45}
              +\frac19\frac2{30}=\frac{671}{2025}<\frac13.`

For $`(3,3,3)`, both handle terms reduce to $`(0,3,3)` in genus two, so

$$`C\le\frac79\frac8{25}+\frac29\frac13
              +\frac19\frac2{30}=\frac{223}{675}<\frac13.`

Together with dilaton, the one- and two-point bounds and the genus-one
base, this proves every initial case $`h\le7`.

*Parameters and scope.* g≥1,n≥1, top-dimensional nonnegative tuples d; the final lemma requires all d\_i>0. h is complexity; h1,h2 are child complexities with h1+h2=h−1; all subset allocations and node degrees retain their exact source ranges.

*Formalization boundary.* The point edge formula, step, monotone limit, genus one exceptions and exact genus two and three data feed the complete bound through complexity seven on the joint theory.
:::

:::proof "v5:claim:primitive-low-complexity-bases" (uses := "v5:claim:primitive-separating-weight, v5:eq:primitive-dvv, v5:eq:primitive-string, v5:ext:one-point, v5:ext:stirling, v5:ext:two-point")

Computes the exact one-point a\_g sequence. Bounds the two-point cores by the string endpoint b\_g. The explicit monotone b\_g sequence has limit 1/pi<8/25. Computes the displayed genus-one values and one-zero genus-two bound. Computes the three positive genus-two cores and bounds the three genus-three cores. The genus-three separating contribution is at most 2/30 times 1/9.

:::

:::proposition "v5:claim:primitive-upper-induction" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.signedPrimitive_upper_aux, WP.pureC_primitive_upper, WP.actual_signedPrimitive_upper_aux, WP.actual_pureC_primitive_upper") (uses := "v5:def:stable, v5:eq:H4")
%%%
source := { document := "paper-v5", spans := #[{ page := "115", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Primitive upper induction step", text := some { path := "source/arxiv-v5/appB-primitive-bounds.tex", startLine := 169, endLine := 196 } }] }
%%%

*Primitive upper induction step.*

At h≥8, remove ones and choose a minimum degree. The d≥3 and d=2 handle excess bounds fit the true increment F(h)−F(h−1).



Induction step.
Let $`\mathbf d` have no entry equal to one (ones having been removed by
dilaton) and complexity $`h\ge8`; assume $`n\ge3` and choose a
minimal degree $`d=d_1\ge2`. If $`d\ge3`, all handle children except
the two endpoint terms have positive degrees. Each endpoint has one
zero and at most one degree-one entry. Removing that entry if necessary
and applying string bounds it by
$`(1+2/(3(h-3)))F(h-1)`. The total endpoint weight is $`4/(3(h-1))`.
Since $`F\le1`, the excess over $`F(h-1)` is at most

$$`\frac{8}{9(h-1)(h-3)}+\frac2{(h-1)(h-2)}
 \le\frac{46}{15(h-1)(h-2)}<F(h)-F(h-1).`

If $`d=2`, the handle has two zeros. Two string steps, allowing an
intervening dilaton step, give the factor

$$`R_h=\frac{(3h-5)(3h-10)}{(3h-6)(3h-12)}.`

The resulting positive tuples have complexity at most $`h-3`.
The handle weight is $`2/(3(h-1))`, and

$$`\frac{2(R_h-1)}{3(h-1)}
 =\frac{2(9h-22)}{27(h-4)(h-1)(h-2)}
 \le\frac{25}{27(h-1)(h-2)}.`

Adding separation gives $`79/(27(h-1)(h-2))`, again below the increment
of $`F`. This closes the induction and proves the upper bound.

*Parameters and scope.* g≥1,n≥1, top-dimensional nonnegative tuples d; the final lemma requires all d\_i>0. h is complexity; h1,h2 are child complexities with h1+h2=h−1; all subset allocations and node degrees retain their exact source ranges.

*Formalization boundary.* The signed estimate bounds each positive tuple by the complexity majorant. Its natural-degree consequence is the upper bound one. The application fixes the intersection theory to the joint WP construction.
:::

:::proof "v5:claim:primitive-upper-induction" (uses := "v5:claim:primitive-scalar-majorant, v5:claim:primitive-separating-weight, v5:eq:primitive-dvv, v5:eq:primitive-string")

Remove ones and bound the one-/two-zero handle children by the exact string factors. Choose a minimum positive degree and compare its convex linear part against F(h−1). Its increment is exactly 4/\[(h−1)(h−2)\]. The remaining separating excess is at most 2/\[(h−1)(h−2)\].

:::
