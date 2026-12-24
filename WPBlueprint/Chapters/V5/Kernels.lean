import Papers.WP.Proof.Statements
import Papers.WP.Proof.Analysis.BesselQuotientBounds
import Papers.WP.Proof.Analysis.BesselZeros
import Papers.WP.Proof.Analysis.KernelCoefficientReality
import Papers.WP.Proof.Analysis.UniformKernelRealMoments
import Papers.WP.Proof.Analysis.BesselBranches
import Papers.WP.Proof.Analysis.BesselDictionary
import Papers.WP.Proof.Analysis.BesselSignBounds
import Papers.WP.Proof.Analysis.CriticalKernelLimits
import Papers.WP.Proof.Analysis.DeflatedKernel
import Papers.WP.Proof.Analysis.HKernelUniform
import Papers.WP.Proof.Analysis.HKernelZeroFree
import Papers.WP.Proof.Analysis.HarmonicLaw
import Papers.WP.Proof.Analysis.HarmonicLocalLimit
import Papers.WP.Proof.Analysis.KernelMomentBounds
import Papers.WP.Proof.Analysis.KernelPositivity
import Papers.WP.Proof.Analysis.KernelZeros
import Papers.WP.Proof.Analysis.ParameterDerivatives
import Papers.WP.Proof.Analysis.ParameterIdentities
import Papers.WP.Proof.Analysis.StationaryAnalytic
import Papers.WP.Proof.Analysis.StationaryQ
import Papers.WP.Proof.Analysis.UniformKernelMoments
import Papers.WP.Proof.Statements.Basic
import Papers.WP.Proof.Statements.Kernels
import Papers.WP.Proof.Statements.Parameter
import Papers.WP.Proof.Statements.ParameterDefinitions
import Papers.WP.Proof.Statements.V5.Foundations.GenericClassics
import Papers.WP.Proof.Statements.V5.Foundations.KernelStatements
import Papers.WP.Proof.Statements.V5.Foundations.ScalarComplements
import Verso
import VersoManual
import VersoBlueprint

/-! Generated v5 mathematical Blueprint chapter; see audit/v5/targets.json. -/

open Verso.Genre Verso.Genre.Manual Informal

set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.style.emptyLine false

#doc (Manual) "v5: Entire kernels and the stationary parameter" =>

# v5: Entire kernels and the stationary parameter

Source: paper v5. Informal statements and proof outlines below do not constitute checked Lean proofs.

:::definition "v5:def:bessel" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.X, WP.XR, WP.a, WP.y₀, WP.xCritical, WP.inverseY, WP.besselJ₀, WP.besselJ₁, WP.firstJ₀Zero, WP.bessel_dictionary, WP.bessel_branches")
%%%
source := { document := "paper-v5", spans := #[{ page := "19", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Bessel base and physical inverse branch", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 32, endLine := 37 } }] }
%%%

*Bessel base and physical inverse branch.*

Define X,a,y0,xc and the inverse physical branch with the paper normalization.



$$`X(y)=\sum_{j\ge0}\frac{(-1)^j y^{j+1}}{j!(j+1)!}=\sqrt y J_1(2\sqrt y),\qquad a(y)=X'(y)=J_0(2\sqrt y).`

The factorial series is the entire definition, so the displayed Bessel forms have their removable interpretation at zero. Let $`y_0=j_{0,1}^2/4` be the first positive zero of a and $`x_c=X(y_0)`. The physical inverse branch $`Y(x)` is characterized by $`X(Y(x))=x`, $`Y(0)=0` and $`Y(x)\in[0,y_0)` for $`x\in[0,x_c)`. Existence, range and derivative signs are separate mathematical obligations; the branch is not an arbitrary auxiliary function.

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:def:bessel"

The convergent factorial series fixes the entire function. The Bessel identities are the same normalizations; first-zero existence and inverse-branch properties must be proved from the actual series, not assumed as new paper axioms.

:::

:::definition "v5:eq:P1" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.K, WP.H, WP.kernel_series") (uses := "v5:def:bessel")
%%%
source := { document := "paper-v5", spans := #[{ page := "19", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:P1", citation := "2.1 — The two entire recursion kernels", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 39, endLine := 46 } }] }
%%%

*2.1 — The two entire recursion kernels.*

Define K\_Y and H\_Y by the indicated integrals and convergent entire series; derivatives are those of X.



$$`\begin{aligned}
 K_Y(z)&=\int_0^1X'\bigl(Y+\tfrac z2(1-s^2)\bigr)\,\mathrm{d}s
       =\sum_{\ell\ge0}\frac{X^{(\ell+1)}(Y)}{(2\ell+1)!!}z^\ell,\\
 H_Y(z)&=3\int_0^1s^2X'\bigl(Y+\tfrac z2(1-s^2)\bigr)\,\mathrm{d}s
       =\sum_{\ell\ge0}\frac{3X^{(\ell+1)}(Y)}{(2\ell+3)!!}z^\ell.
 \end{aligned}`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:P1" (uses := "v5:ext:beta-integral")

Expand the entire factorial series under the two compact integrals, integrate coefficientwise, and evaluate the beta factors; the definitions are the displayed integral formulas.

:::

:::proposition "v5:eq:P2" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.kernel_differential") (uses := "v5:def:bessel, v5:eq:P1")
%%%
source := { document := "paper-v5", spans := #[{ page := "19", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:P2", citation := "2.2 — Kernel differential identity", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 46, endLine := 48 } }] }
%%%

*2.2 — Kernel differential identity.*

The kernel series satisfy K\_Y=H\_Y+(2/3)z∂\_zH\_Y.



$$`K_Y=H_Y+\tfrac23z\partial_zH_Y.`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:P2" (uses := "v5:eq:P1")

Multiplying the H coefficient by 1+2l/3 gives the K coefficient.

:::

:::lemma_ "v5:lem:kernel-zeros" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.kernel_zeros, WP.derivX_ne_zero_of_norm_lt") (uses := "v5:def:bessel, v5:eq:P1")
%%%
source := { document := "paper-v5", spans := #[{ page := "19", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:kernel-zeros", citation := "2.1 — Real zeros", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 52, endLine := 61 } }] }
%%%

*2.1 — Real zeros.*

The signs, first-zero bound, positive-real zero distribution and simple genus-zero K product hold on exactly the intervals stated in Lemma 2.1.



On $`[0,\pi^2/4]`, $`X(y)>0` for $`y>0`, $`X''<0`, and $`X'''>0`.
Moreover $`y_0<3/2`; in particular $`X(Y)\le Y<3/2` for
$`0\le Y\le y_0`. All zeros of $`a(y)` are positive real; in particular
$`a` has no zeros in $`|y|<y_0`. For $`0\le Y<y_0`, every zero of
$`K_Y` is positive and simple, and

$$`K_Y(z)=a(Y)\prod_{j\ge1}(1-z/r_j(Y)),
 \qquad 0<r_1(Y)<r_2(Y)<\cdots.`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* The first positive zero also bounds the complex zero-free disk. The product is normalized by the value at the origin.
:::

:::proof "v5:lem:kernel-zeros" (uses := "v5:claim:X-signs-and-first-zero-bound, v5:claim:a-positive-real-zero-product, v5:eq:P5")

Supplies all sign and first-zero assertions. Supplies positive-real zeros and the zero-free base-a disk. Supplies all positive simple K zeros and the exact canonical product.

:::

:::proposition "v5:eq:P5" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.kernel_zeros") (uses := "v5:def:bessel, v5:eq:P1")
%%%
source := { document := "paper-v5", spans := #[{ page := "19", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:P5", citation := "2.3 — Genus-zero product for the deformed kernel", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 57, endLine := 60 } }] }
%%%

*2.3 — Genus-zero product for the deformed kernel.*

For 0≤Y<y0 all K\_Y zeros are simple, positive, ordered and exhaust the genus-zero product.



$$`K_Y(z)=a(Y)\prod_{j\ge1}(1-z/r_j(Y)),
 \qquad 0<r_1(Y)<r_2(Y)<\cdots.`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:P5" (uses := "v5:claim:K-real-zero-count, v5:eq:P4, v5:ext:hadamard-order-half, v5:ext:rouche")

The real zeros furnish exactly 2N zeros inside each comparison circle. The quotient approaches one uniformly on the boundary. The strict large-circle comparison excludes additional nonreal zeros by equal multiplicity count. The order-one-half kernel then has the asserted genus-zero product.

:::

:::lemma_ "v5:lem:kernel-positivity" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.log_kernel_series, WP.kernel_positivity, WP.kernel_coefficients_real") (uses := "v5:def:bessel, v5:eq:P1")
%%%
source := { document := "paper-v5", spans := #[{ page := "20", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:kernel-positivity", citation := "2.2 — Coefficient positivity", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 74, endLine := 86 } }] }
%%%

*2.2 — Coefficient positivity.*

The claim is coefficientwise in the parameter Taylor series, stronger than positivity at each real Y, and includes real h>0 inverse H powers.



For $`0\le Y<y_0`,

$$`\log\frac{a(Y)}{H_Y(z)}=\sum_{m\ge1}t_m(Y)z^m,
 \qquad t_m^{(q)}(0)\ge0\quad(m\ge1,q\ge0),\quad t_m(0)>0,`

 where each $`t_m` is analytic on $`|Y|<y_0` and its Taylor
series at zero converges to $`t_m(Y)` there. Consequently $`H_Y^{-h}`
has strictly positive Taylor coefficients for every real $`h>0`, and
$`-H_Y'/H_Y` has nonnegative coefficients. Moreover every Taylor
coefficient in $`Y` of

$$`\widehat\vartheta_\ell(Y):=a(Y)[z^\ell]K_Y(z)^{-1}`

 is nonnegative, and the same holds for $`a^{-1}` and for
$`\vartheta_\ell=[z^\ell]K_Y^{-1}`.

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* For real parameters the imaginary parts vanish. The real-part bounds therefore give the signs of the Taylor coefficients themselves. The logarithm uses the analytic branch at the positive value at zero.
:::

:::proof "v5:lem:kernel-positivity" (uses := "v5:claim:a-positive-real-zero-product, v5:eq:P6, v5:eq:P8")

Gives all t\_m derivative signs and true parameter analyticity, hence H inverse-power positivity. The sinc initial product and same induction give K logarithmic coefficient positivity. The a product gives positivity of a inverse, completing the unnormalized K inverse claim.

:::

:::proposition "v5:eq:P6" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.logKernelCoeff, WP.log_kernel_series, WP.kernel_positivity, WP.kernel_coefficients_real") (uses := "v5:def:bessel, v5:eq:P1")
%%%
source := { document := "paper-v5", spans := #[{ page := "20", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:P6", citation := "2.4 — Parameter-coefficient positivity of log(a/H)", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 75, endLine := 78 } }] }
%%%

*2.4 — Parameter-coefficient positivity of log(a/H).*

The functions t\_m are analytic on |Y|<y0, have nonnegative derivatives of every order at zero and positive initial values.



$$`\log\frac{a(Y)}{H_Y(z)}=\sum_{m\ge1}t_m(Y)z^m,
 \qquad t_m^{(q)}(0)\ge0\quad(m\ge1,q\ge0),\quad t_m(0)>0,`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* The logarithm has a convergent series near zero. All the parameter derivatives at zero in the sign assertion are real.
:::

:::proof "v5:eq:P6" (uses := "v5:claim:H0-positive-simple-zeros, v5:claim:a-positive-real-zero-product, v5:eq:P7")

Simultaneous induction over derivative order preserves coefficient nonnegativity in each finite recurrence. Positive initial logarithmic coefficients start that induction. The zero-free a disk makes each logarithmic coefficient analytic throughout |Y|<y0, so its Taylor series actually converges there.

:::

:::definition "v5:eq:P9" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.barK, WP.barH, WP.A") (uses := "v5:def:bessel, v5:eq:P1")
%%%
source := { document := "paper-v5", spans := #[{ page := "20", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:P9", citation := "2.5 — Normalized kernels and A", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 99, endLine := 103 } }] }
%%%

*2.5 — Normalized kernels and A.*

Normalize at the first positive root r; A=Hbar\_Y(1)/3.



$$`\bar K_Y(w)=K_Y(rw)/a(Y),\qquad
 \bar H_Y(w)=H_Y(rw)/a(Y),\qquad
 A(Y)=\bar H_Y(1)/3.`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:P9" (uses := "v5:eq:P5")

Its simple first positive root supplies the rescaling radius.

:::

:::proposition "v5:claim:H-zero-free-unit-disk" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Analysis.H_integral_K, WP.Analysis.H_re_pos_to_r, WP.Analysis.H_zero_free_closed_disk") (uses := "v5:def:bessel, v5:eq:P1, v5:eq:P9")
%%%
source := { document := "paper-v5", spans := #[{ page := "20", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — H has no zero up to the first K radius", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 103, endLine := 112 } }] }
%%%

*H has no zero up to the first K radius.*

The exact K/H integral identity gives real positivity up to r; Pringsheim then excludes complex zeros of modulus at most r.



The first zero $`r` is simple and varies analytically. Integration
of {bpref "v5:eq:P2"}[equation 2.2] gives

$$`H_Y(z)=\frac3{2z^{3/2}}\int_0^zv^{1/2}K_Y(v)\,\mathrm{d}v,`

 so $`H_Y(z)>0` on $`[0,r]`. Since $`H_Y^{-1}` has nonnegative
Taylor coefficients, its radius of convergence exceeds $`r`. Indeed, by
Pringsheim's theorem a power series with nonnegative coefficients is
singular at the positive point of its circle of convergence; if the
radius were at most $`r`, that point would be a zero of $`H_Y` in
$`(0,r]`. In particular $`H_Y` has no complex zero of modulus at most
$`r`.

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:claim:H-zero-free-unit-disk" (uses := "v5:eq:P2, v5:eq:P5, v5:ext:pringsheim, v5:lem:kernel-positivity")

Integrate the differential identity to express H as the weighted integral of K. The first positive K root gives K>0 before r and hence H>0 up to r. H inverse has nonnegative coefficients. A smaller inverse-H convergence radius would force a positive H zero, contradicting the integral positivity.

:::

:::proposition "v5:eq:P10" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.critical_kernel_limits") (uses := "v5:def:bessel, v5:eq:P1, v5:eq:P9")
%%%
source := { document := "paper-v5", spans := #[{ page := "20", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:P10", citation := "2.6 — Critical rescaled kernel limits", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 115, endLine := 119 } }] }
%%%

*2.6 — Critical rescaled kernel limits.*

As Y tends to y0, r~3a/b and Kbar,Hbar converge locally uniformly in complex w to 1−w and 1−3w/5.



$$`r(Y)\sim3a(Y)/b,\qquad
 \bar K_Y(w)\longrightarrow1-w,\qquad
 \bar H_Y(w)\longrightarrow1-3w/5.`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:P10" (uses := "v5:claim:X-signs-and-first-zero-bound, v5:eq:P1")

The nonzero negative derivative at y0 fixes the simple linear kernel expansion. Taylor-expand the actual kernels and their first-root equation at Y=y0,r=0.

:::

:::proposition "v5:claim:common-rescaled-analytic-disk" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Analysis.barH_uniform_zero_free, WP.Analysis.deflatedBarK_uniform_zero_free, WP.Analysis.weightGenerating_uniform_analytic, WP.Analysis.weight_moments_uniform") (uses := "v5:def:bessel, v5:eq:P1, v5:eq:P9")
%%%
source := { document := "paper-v5", spans := #[{ page := "20", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Common normalized analytic disks", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 119, endLine := 133 } }] }
%%%

*Common normalized analytic disks.*

Critical removable limits, compactness and nonvanishing give common radii >1 for inverse Hbar and (1−w)/Kbar, with uniform bounds.



These convergences are locally uniform in complex $`w`. The family
therefore extends continuously to $`Y=y_0`. Compactness and
nonvanishing on the closed unit disk give one $`\eta>0` such that all
$`\bar H_Y^{-1}` are analytic and uniformly bounded on
$`|w|\le1+\eta`, including this endpoint. Likewise $`\bar K_Y/(1-w)`
is nonvanishing on a common disk of radius greater than one: its zeros
are the higher positive roots from {bpref "v5:eq:P5"}[equation 2.3], and {bpref "v5:eq:P10"}[equation 2.6] treats the endpoint.
Consequently, with $`\theta_{-1}=0`,

$$`1=\theta_0\le\theta_1\le\cdots\le C,
 \quad \theta_\ell=[w^\ell]\bar K_Y(w)^{-1},
 \quad w_\ell:=\theta_\ell-\theta_{\ell-1}\ge0,
 \quad\sup_Y\sum_{\ell\ge0}(1+\ell)^q w_\ell<\infty.`

 Indeed $`\sum w_\ell w^\ell=(1-w)/\bar K_Y(w)` is the inverse
product over the higher roots. It has nonnegative coefficients and a
common analytic disk. Also $`A(Y)` is bounded above and away from zero.

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:claim:common-rescaled-analytic-disk" (uses := "v5:claim:H-zero-free-unit-disk, v5:eq:P10, v5:eq:P5, v5:ext:cauchy-coefficient")

Removable endpoint limits supply the critical member of the family. Each rescaled H is zero-free on the closed unit disk. After dividing by 1-w, higher K roots remain strictly outside the unit disk. One common larger disk from compactness yields uniform coefficient bounds.

:::

:::proposition "v5:eq:P11" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.theta, WP.weight, WP.uniform_kernel_moments, WP.uniform_kernel_real_moments") (uses := "v5:def:bessel, v5:eq:P1, v5:eq:P9")
%%%
source := { document := "paper-v5", spans := #[{ page := "20", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:P11", citation := "2.7 — Uniform normalized kernel coefficients and moments", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 126, endLine := 131 } }] }
%%%

*2.7 — Uniform normalized kernel coefficients and moments.*

On the closed parameter interval θ\_0=1, θ\_ℓ increase to a uniform bound, increments w\_ℓ≥0 have every fixed polynomial moment uniformly bounded.



$$`1=\theta_0\le\theta_1\le\cdots\le C,
 \quad \theta_\ell=[w^\ell]\bar K_Y(w)^{-1},
 \quad w_\ell:=\theta_\ell-\theta_{\ell-1}\ge0,
 \quad\sup_Y\sum_{\ell\ge0}(1+\ell)^q w_\ell<\infty.`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* For each real exponent choose a natural number at least as large. Since the increments are nonnegative, the same summable bound applies uniformly to all parameters including the critical endpoint.
:::

:::proof "v5:eq:P11" (uses := "v5:claim:common-rescaled-analytic-disk, v5:eq:P5, v5:ext:cauchy-coefficient")

The higher-root inverse product has nonnegative coefficients, giving nonnegative theta increments. The increment generating function has a common analytic radius >1. Uniform exponential coefficient bounds imply every fixed polynomial moment.

:::

:::proposition "v5:claim:uniform-harmonic-law-inputs" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.harmonic_law") (uses := "v5:def:bessel, v5:eq:P1, v5:eq:P9")
%%%
source := { document := "paper-v5", spans := #[{ page := "20", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Uniform aperiodic harmonic law inputs", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 135, endLine := 142 } }] }
%%%

*Uniform aperiodic harmonic law inputs.*

The actual PGF has positive masses at 0,1 bounded below, uniform exponential moments, mean 3/2 and variance bounded above/below; the endpoint variance is 15/4.



Finally,

$$`P_Y(w)=\frac{\bar H_Y(1)}{\bar H_Y(w)}`

 is the probability generating function of a nonnegative integer
variable. Its probabilities at zero and one have uniform positive lower
bounds, its exponential moments are uniformly bounded, and {bpref "v5:eq:P2"}[equation 2.2] at the
first root gives mean $`3/2`. Its variance $`\sigma_Y^2` is bounded
above and away from zero. At $`Y=y_0` the law is geometric, with
generating function $`(2/5)/(1-3w/5)`, so its variance is $`15/4`.

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:claim:uniform-harmonic-law-inputs" (uses := "v5:claim:common-rescaled-analytic-disk, v5:eq:P10, v5:eq:P12, v5:eq:P2")

Defines the actual parameter-indexed integer law. At the first root it forces the mean exactly 3/2. Supplies common exponential moments and uniform coefficient continuity. The critical law is geometric with variance 15/4; positive masses at 0,1 give a uniform variance lower bound.

:::

:::definition "v5:eq:P12" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.harmonicPGF, WP.harmonicMass, WP.harmonicVariance, WP.harmonic_law") (uses := "v5:def:bessel, v5:eq:P1, v5:eq:P9")
%%%
source := { document := "paper-v5", spans := #[{ page := "20", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:P12", citation := "2.8 — Harmonic probability generating function", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 135, endLine := 137 } }] }
%%%

*2.8 — Harmonic probability generating function.*

Define P\_Y(w)=Hbar\_Y(1)/Hbar\_Y(w).



$$`P_Y(w)=\frac{\bar H_Y(1)}{\bar H_Y(w)}`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:P12" (uses := "v5:lem:kernel-positivity")

Normalizing the positive inverse-H series at w=1 produces a probability law.

:::

:::proposition "v5:eq:P13" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.harmonic_local_limit") (uses := "v5:def:bessel, v5:eq:P1, v5:eq:P9")
%%%
source := { document := "paper-v5", spans := #[{ page := "21", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:P13", citation := "2.9 — Uniform lattice local central limit estimate", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 146, endLine := 150 } }] }
%%%

*2.9 — Uniform lattice local central limit estimate.*

For each fixed L, the Gaussian lattice estimate holds uniformly over Y and integer m with |m−3h/2|≤L√h; h is a positive integer tending to infinity.

For each fixed L, as the positive integer h→∞, uniformly in Y∈\[0,y0\] and integer m with |m−3h/2|≤Lsqrt(h).

$$`\Pr(S_h=m)=\frac1{\sqrt{2\pi h\sigma_Y^2}}
     \exp\!\left(-\frac{(m-3h/2)^2}{2h\sigma_Y^2}\right)
       +o(h^{-1/2}).`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:P13" (uses := "v5:claim:uniform-harmonic-law-inputs, v5:ext:fourier")

Split the Fourier integral into a fixed neighborhood of zero and its complement. The latter decays exponentially uniformly; the former converges after Gaussian rescaling with a common dominated bound. This is a new parameter-uniform estimate, not an imported uniform CLT.

:::

:::definition "v5:def:cusp-euler-density" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.Psi, WP.euler") (uses := "v5:def:bessel, v5:eq:SP2")
%%%
source := { document := "paper-v5", spans := #[{ page := "21", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Cusp-weight density and Euler derivative", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 192, endLine := 196 } }] }
%%%

*Cusp-weight density and Euler derivative.*

Define Psi(x)=lambda(Y(x))/2 and the Euler derivative in the actual cusp weight x.



For the local-limit arguments we view $`\lambda` as a function of the cusp
weight and put

$$`\Psi(x)=\lambda(Y(x))/2,\qquad x=X(Y),\qquad
 \mathscr D=x\frac{\mathrm{d}}{\mathrm{d}x}.`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:def:cusp-euler-density"

Compose the actual density with the physical inverse branch and define the Euler derivative; its monotonicity and endpoint estimates are proved separately in the parameter lemma.

:::

:::lemma_ "v5:lem:parameter" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.parameter_regular, WP.parameter_critical, WP.parameter_cusp_weight, WP.parameter_analytic_expansions, WP.stationary_root") (uses := "v5:def:bessel, v5:def:cusp-euler-density, v5:eq:SP1, v5:eq:SP2")
%%%
source := { document := "paper-v5", spans := #[{ page := "21", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:parameter", citation := "3.1 — The parameter", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 198, endLine := 247 } }] }
%%%

*3.1 — The parameter.*

All four parts use the actual root T∈(y0,π²/4\], its analytic branch, positive action, bijective density, and the explicit two-endpoint analytic expansions.



-  The root $`T(Y)` of {bpref "v5:eq:SP1"}[equation 1.2] in $`(y_0,\pi^2/4]` exists, is unique and depends
analytically on $`Y\in[0,y_0)`. One has $`T(0)=\pi^2/4`,
$`-1\le T'<0`, $`T''>0`, and $`T\to y_0` as $`Y\to y_0`. Moreover
$`I>0`.

-  Put

$$`J(Y)=\int_0^1X(T-\Delta s^2)\,\mathrm{d}s
     =X(Y)+\frac{I(Y)}{\sqrt\Delta},
 \qquad
 \beta(Y)=\frac{X(Y)}{J(Y)}=
           \frac{\lambda(Y)}{2+\lambda(Y)}.`

 Then $`\beta'>0`, and $`\lambda` is an analytic strictly
increasing bijection from $`[0,y_0)` onto $`[0,\infty)`. At $`Y=0`,
$`\Delta=T=\pi^2/4`, $`I(0)=\pi/4`, $`J(0)=1/2`, and
$`\lambda(Y)=4Y+O(Y^2)`.

-  Put $`\delta=y_0-Y` and $`b=-X''(y_0)=x_c/y_0>0`. As
$`\delta\to0`,

$$`\Delta=\frac32\delta+O(\delta^2),\qquad
 I(Y)=\frac{8b}{45}\Delta^{5/2}(1+O(\Delta)),`



$$`\lambda\sim\frac{45x_c}{4b}\Delta^{-2}
       =\frac{45j_{0,1}^2}{16}\Delta^{-2},`

 and consequently

$$`\mathcal B(\lambda)\sim
 \frac{\pi^2}{3\sqrt5\,j_{0,1}}\sqrt\lambda,\qquad
 \mathcal C(\lambda)\sim\frac{\pi^2}{x_c}\lambda.`

 Also $`\Delta\asymp\sqrt{1-\beta}`.

-  The function $`\Psi` is analytic and strictly increasing for
$`0<x<x_c`. With $`\varepsilon=1-x/x_c`,

$$`\begin{array}{ll}
 x\downarrow0:&
 \Psi=2x+O(x^2),\quad\mathscr D\Psi=2x+O(x^2),\quad
 \mathscr D^2\Psi=2x+O(x^2),\\[1mm]
 x\uparrow x_c:&
 \displaystyle\Psi=\frac5{4\varepsilon}(1+O(\sqrt\varepsilon)),\quad
 \mathscr D\Psi=\frac5{4\varepsilon^2}(1+O(\sqrt\varepsilon)),\quad
 \mathscr D^2\Psi=O(\varepsilon^{-3}).
 \end{array}`

 These expansions arise from convergent analytic expansions
in $`x` or $`\sqrt\varepsilon`. In particular $`\Psi^2/(\mathscr D\Psi)`
has finite endpoint limits $`0` and $`5/4`, and is bounded on the full
interval.

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:lem:parameter" (uses := "v5:claim:stationary-root-branch, v5:eq:SP10, v5:eq:SP11, v5:eq:SP12, v5:eq:SP13, v5:eq:SP14, v5:eq:SP15, v5:eq:SP16")

Establishes part (i) root range, uniqueness, analyticity and derivatives. Establishes action positivity. Establishes the exact J and beta identities. Gives strict bijectivity and the zero-endpoint constants. Gives critical Delta/action expansions. Gives density asymptotics and the Delta–beta comparison. Gives both density profile asymptotics. Gives part (iv) and bounded Psi²/(D Psi).

:::

:::proposition "v5:eq:SP11" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.J, WP.J_action_identity, WP.beta_density_identity") (uses := "v5:def:bessel, v5:eq:SP1, v5:eq:SP2")
%%%
source := { document := "paper-v5", spans := #[{ page := "21", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:SP11", citation := "3.1 — J and beta identities", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 204, endLine := 211 } }] }
%%%

*3.1 — J and beta identities.*

Define J by the displayed integral; integration by parts gives J=X+I/√Δ and beta=X/J=lambda/(2+lambda).



$$`J(Y)=\int_0^1X(T-\Delta s^2)\,\mathrm{d}s
     =X(Y)+\frac{I(Y)}{\sqrt\Delta},
 \qquad
 \beta(Y)=\frac{X(Y)}{J(Y)}=
           \frac{\lambda(Y)}{2+\lambda(Y)}.`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:SP11" (uses := "v5:eq:SP1")

Integrate by parts in J and use the actual definitions of I,Delta,lambda.

:::

:::proposition "v5:eq:SP13" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.parameter_critical") (uses := "v5:def:bessel, v5:eq:SP1, v5:eq:SP2")
%%%
source := { document := "paper-v5", spans := #[{ page := "21", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:SP13", citation := "3.2 — Critical Delta and action expansions", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 216, endLine := 220 } }] }
%%%

*3.2 — Critical Delta and action expansions.*

As δ=y0−Y→0+, Δ=(3/2)δ+O(δ²), I=(8b/45)Δ^(5/2)(1+O(Δ)).



$$`\Delta=\frac32\delta+O(\delta^2),\qquad
 I(Y)=\frac{8b}{45}\Delta^{5/2}(1+O(\Delta)),`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:SP13" (uses := "v5:claim:stationary-root-branch, v5:eq:SP1")

Implicit expansion extends at the critical pair and gives T′=−1/2 there. Substitute the linear Taylor expansion of X′ in the actual action integral to compute 8b/45.

:::

:::proposition "v5:eq:SP14" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.parameter_critical, WP.bessel_branches") (uses := "v5:def:bessel, v5:eq:SP1, v5:eq:SP2")
%%%
source := { document := "paper-v5", spans := #[{ page := "22", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:SP14", citation := "3.3 — Critical density asymptotic", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 220, endLine := 224 } }] }
%%%

*3.3 — Critical density asymptotic.*

lambda~45xc/(4b) Δ^-2, with b=xc/y0 and y0=j01²/4.



$$`\lambda\sim\frac{45x_c}{4b}\Delta^{-2}
       =\frac{45j_{0,1}^2}{16}\Delta^{-2},`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:SP14" (uses := "v5:def:bessel, v5:eq:SP13")

Insert the critical action and Delta expansions into lambda=2Xsqrt(Delta)/I. b=xc/y0 and y0=j01²/4 convert the constants exactly.

:::

:::proposition "v5:eq:SP15" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.parameter_critical") (uses := "v5:def:bessel, v5:eq:SP1, v5:eq:SP2")
%%%
source := { document := "paper-v5", spans := #[{ page := "22", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:SP15", citation := "3.4 — Large-density comparison profiles", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 224, endLine := 229 } }] }
%%%

*3.4 — Large-density comparison profiles.*

The B and C profiles have the displayed √lambda and lambda asymptotics with exact constants.



$$`\mathcal B(\lambda)\sim
 \frac{\pi^2}{3\sqrt5\,j_{0,1}}\sqrt\lambda,\qquad
 \mathcal C(\lambda)\sim\frac{\pi^2}{x_c}\lambda.`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:SP15" (uses := "v5:eq:SP14, v5:eq:SP3")

Invert the leading Delta-density relation. Substitute into the actual B and C profile definitions.

:::

:::proposition "v5:eq:SP16" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.parameter_cusp_weight, WP.parameter_analytic_expansions") (uses := "v5:def:bessel, v5:def:cusp-euler-density, v5:eq:SP1, v5:eq:SP2")
%%%
source := { document := "paper-v5", spans := #[{ page := "22", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:SP16", citation := "3.5 — Analytic endpoint expansions for Psi and Euler derivatives", text := some { path := "source/arxiv-v5/02-kernels-parameter.tex", startLine := 231, endLine := 242 } }] }
%%%

*3.5 — Analytic endpoint expansions for Psi and Euler derivatives.*

Psi and its first two Euler derivatives have the two displayed endpoint expansions, arising from convergent analytic series, not by differentiating a pointwise O-term.



$$`\begin{array}{ll}
 x\downarrow0:&
 \Psi=2x+O(x^2),\quad\mathscr D\Psi=2x+O(x^2),\quad
 \mathscr D^2\Psi=2x+O(x^2),\\[1mm]
 x\uparrow x_c:&
 \displaystyle\Psi=\frac5{4\varepsilon}(1+O(\sqrt\varepsilon)),\quad
 \mathscr D\Psi=\frac5{4\varepsilon^2}(1+O(\sqrt\varepsilon)),\quad
 \mathscr D^2\Psi=O(\varepsilon^{-3}).
 \end{array}`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:SP16" (uses := "v5:eq:SP12, v5:eq:SP13, v5:eq:SP14")

At zero use lambda=4Y+O(Y²) and X(Y)=Y+O(Y²). At criticality use xc−X(Y)=(b/2)(y0−Y)²(1+O(y0−Y)); differentiate the convergent analytic expansions, not an uncontrolled O-term.

:::

:::proposition "v5:claim:X-signs-and-first-zero-bound" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.bessel_signs_pi_interval, WP.bessel_quotient_at_origin, WP.bessel_cubic_strictAnti, WP.bessel_third_lower_bound") (uses := "v5:def:bessel")
%%%
source := { document := "paper-v5", spans := #[{ page := "110", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Elementary X signs and first-zero bound", text := some { path := "source/arxiv-v5/appA-kernel-proofs.tex", startLine := 33, endLine := 44 } }] }
%%%

*Elementary X signs and first-zero bound.*

Alternating-series estimates prove X>0 on (0,π²/4\], X″<0, X‴>0 and y0<3/2, independently of deformed K zeros.



We use the elementary identities $`X''(y)=-X(y)/y` and
$`X'''(y)=\sum_{j\ge0}(-1)^jy^j/(j!(j+2)!)`. On
$`[0,\pi^2/4]`, $`X(y)>0` for $`y>0`, $`X''<0`, and $`X'''>0`. For
the first assertion we use the alternating-series
lower bound

$$`X(y)/y\ge1-y/2+y^2/12-y^3/144>0\quad(0\le y\le5/2);`

 the cubic on the right is decreasing and is positive at $`5/2`. The
other assertions follow from the displayed identities and
$`X'''(y)\ge1/2-y/6>0`. Similarly, the partial sum of the series for
$`a(3/2)` through $`j=4` is an upper bound by the alternating-series
test, and it is negative; this proves $`y_0<3/2`. In particular
$`X(Y)\le Y<3/2`.

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* The entire extension of the quotient has value one at zero. The alternating bounds include both endpoints of the closed interval.
:::

:::proof "v5:claim:X-signs-and-first-zero-bound" (uses := "v5:def:bessel")

Use the factorial series and X″=−X/y for alternating partial sums.

:::

:::proposition "v5:claim:a-positive-real-zero-product" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.a_positive_zero_product") (uses := "v5:def:bessel")
%%%
source := { document := "paper-v5", spans := #[{ page := "110", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Base-a positive zeros and genus-zero product", text := some { path := "source/arxiv-v5/appA-kernel-proofs.tex", startLine := 46, endLine := 54 } }] }
%%%

*Base-a positive zeros and genus-zero product.*

The Sturm energy identity forces every a-zero positive real; square-root entire growth gives its genus-zero product.



All zeros of $`a(y)` are positive real. Indeed, if $`a(y)=0`, the
function $`u(s)=J_0(2\sqrt y\,s)` solves $`(su')'+4ysu=0`, is regular
at zero, and vanishes at one. Integration against $`\bar u` gives

$$`4y\int_0^1s|u|^2\,\mathrm{d}s=\int_0^1s|u'|^2\,\mathrm{d}s>0.`

 Since the zeros are positive real and $`y_0` is the smallest of
them, $`a` has no zeros in $`|y|<y_0`. Moreover the series is entire
of order $`1/2`, so its Hadamard product has genus zero and no
nonconstant exponential factor; this product is used in the proof of
Lemma {bpref "v5:lem:kernel-positivity"}[equation 2.2] below.

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* The Bessel derivative has only positive real zeros, with its first zero at the critical endpoint. The strictly increasing list and its genus-zero product give the identity everywhere without an exponential multiplier.
:::

:::proof "v5:claim:a-positive-real-zero-product" (uses := "v5:claim:kernel-entire-growth, v5:ext:hadamard-order-half")

Order one half meets the canonical-product growth hypothesis. Apply the genus-zero factorization after the Sturm energy integral places every zero on the positive real axis.

:::

:::proposition "v5:claim:kernel-entire-growth" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.actual_kernel_entire_order") (uses := "v5:def:bessel")
%%%
source := { document := "paper-v5", spans := #[{ page := "110", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Entire growth required for canonical products", text := some { path := "source/arxiv-v5/appA-kernel-proofs.tex", startLine := 46, endLine := 54 } }] }
%%%

*Entire growth required for canonical products.*

The factorial-series entire function a has order one half; the same series growth argument applies to K\_Y and the explicit H\_0. Thus their canonical products have genus zero once their zero sets have been identified.



All zeros of $`a(y)` are positive real. Indeed, if $`a(y)=0`, the
function $`u(s)=J_0(2\sqrt y\,s)` solves $`(su')'+4ysu=0`, is regular
at zero, and vanishes at one. Integration against $`\bar u` gives

$$`4y\int_0^1s|u|^2\,\mathrm{d}s=\int_0^1s|u'|^2\,\mathrm{d}s>0.`

 Since the zeros are positive real and $`y_0` is the smallest of
them, $`a` has no zeros in $`|y|<y_0`. Moreover the series is entire
of order $`1/2`, so its Hadamard product has genus zero and no
nonconstant exponential factor; this product is used in the proof of
Lemma {bpref "v5:lem:kernel-positivity"}[equation 2.2] below.

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* The entire orders of the derivative, the zero-index kernel and every translated kernel below the critical endpoint are exactly one half. The companion product identity covers the same printed passage.
:::

:::proof "v5:claim:kernel-entire-growth" (uses := "v5:def:bessel")

Factorial denominators give order one half; this growth assertion must be justified, not replaced by positivity.

:::

:::proposition "v5:eq:P3" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.characteristic_identity_off_segment") (uses := "v5:def:bessel, v5:eq:P1")
%%%
source := { document := "paper-v5", spans := #[{ page := "110", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:P3", citation := "B.1 — Characteristic representation of K", text := some { path := "source/arxiv-v5/appA-kernel-proofs.tex", startLine := 62, endLine := 65 } }] }
%%%

*B.1 — Characteristic representation of K.*

For t outside the indicated branch segment, the characteristic solution equals sin t minus the exact integral R\_Y(t); the asymptotic square-root branch is fixed.



$$`\sqrt{t^2-4Y}\ K_Y((t^2-4Y)/2)=\sin t-R_Y(t),\qquad
 R_Y(t)=2\int_0^Y\frac{a(u)}{\sqrt{t^2-4u}}\,\mathrm{d}u.`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Every Y in the full physical half-open interval and every complex t outside the exact excluded real segment; the original asymptotic-to-t branch and actual integral are retained. The original full type is preserved; all result bounds and ordinary auxiliary data are proved, not added as assumptions. The complete source producer is admission-free. Common actual DM/WP realization remains a separate explicit boundary.
:::

:::proof "v5:eq:P3" (uses := "v5:eq:P1")

Coefficient comparison gives the first-order Y,z equation; integrate its characteristics with the Y=0 sinc datum.

:::

:::proposition "v5:claim:K-real-zero-count" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.characteristic_real_zero_count") (uses := "v5:def:bessel, v5:eq:P1")
%%%
source := { document := "paper-v5", spans := #[{ page := "110", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Real zero count by concavity", text := some { path := "source/arxiv-v5/appA-kernel-proofs.tex", startLine := 66, endLine := 79 } }] }
%%%

*Real zero count by concavity.*

For each 0<Y<y0, the characteristic sine correction has one simple zero on the first positive sine interval, two on every subsequent positive interval and none elsewhere on the real axis.



R\_Y(t)\\le\\frac\{2X(Y)\}\{\\sqrt\{t^2-4Y\}\}.
\\\] At $`Y=0`, $`R_0` vanishes identically, as in the sinc formula above. For $`Y>0`, $`\sin t-R_Y(t)` is strictly concave on each positive
sine interval. On the first interval $`(2\sqrt Y,\pi)`, it tends to
zero at the left endpoint, is positive immediately afterwards by
$`K_Y(0)=a(Y)>0`, and is negative at $`\pi`; hence it has exactly one
simple interior zero. On $`(2j\pi,(2j+1)\pi)`, $`j\ge1`, it is
negative at both endpoints and positive at the midpoint, since

$$`R_Y((2j+\tfrac12)\pi)
 <\frac3{\sqrt{(5\pi/2)^2-6}}<1.`

 Strict concavity gives exactly two simple zeros there. Negative sine
intervals contain no zero. For real $`z\le0`, every argument of $`X'`
in {bpref "v5:eq:P1"}[equation 2.1] is less than $`y_0`, where $`X'>0`; for negative arguments
this follows from the positive modified-Bessel series. Thus $`K_Y` has
no nonpositive real zero.

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Every Y in the exact open physical interval; unique first root, unique roots in both printed half intervals for each j>=1, all positive root locations and actual real-trace simplicity, and no nonpositive real kernel zero. The original full type is preserved; all result bounds and ordinary auxiliary data are proved, not added as assumptions. The complete source producer is admission-free. Common actual DM/WP realization remains a separate explicit boundary.
:::

:::proof "v5:claim:K-real-zero-count" (uses := "v5:claim:X-signs-and-first-zero-bound, v5:eq:P3")

The positive decreasing convex correction makes sin(t)−R(t) concave on every positive sine interval. X(Y)<3/2 bounds the midpoint correction below one; X′>0 for arguments below y0 excludes nonpositive z zeros.

:::

:::proposition "v5:eq:P4" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.characteristic_large_circle_rate") (uses := "v5:def:bessel, v5:eq:P1")
%%%
source := { document := "paper-v5", spans := #[{ page := "111", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:P4", citation := "B.2 — Large-circle Rouche comparison", text := some { path := "source/arxiv-v5/appA-kernel-proofs.tex", startLine := 83, endLine := 87 } }] }
%%%

*B.2 — Large-circle Rouche comparison.*

On |t|=(N+1/2)π the quotient G\_Y(t)/(sin t/t)=1+O(N^-1); the error is uniform for the compact parameter range used.



$$`\frac{G_Y(t)}{\sin t/t}
 =\frac t{\sqrt{t^2-4Y}}
    \left(1-\frac{R_Y(t)}{\sin t}\right)=1+O(N^{-1}).`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. One universal positive C and integer N0 precede every N>=N0, every Y in the full closed physical interval, and every t on the required half-integer pi circle. The original full type is preserved; all result bounds and ordinary auxiliary data are proved, not added as assumptions. The complete source producer is admission-free. Common actual DM/WP realization remains a separate explicit boundary.
:::

:::proof "v5:eq:P4" (uses := "v5:claim:X-signs-and-first-zero-bound, v5:eq:P3")

Use the characteristic representation outside its branch segment and the square root asymptotic to t. The bounded correction integral is O(1/N) uniformly on the large circles.

:::

:::proposition "v5:eq:P7" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.h_logarithm_positive_recurrence") (uses := "v5:def:bessel, v5:eq:P1")
%%%
source := { document := "paper-v5", spans := #[{ page := "111", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:P7", citation := "B.3 — Positive differential recurrence for H logarithms", text := some { path := "source/arxiv-v5/appA-kernel-proofs.tex", startLine := 112, endLine := 117 } }] }
%%%

*B.3 — Positive differential recurrence for H logarithms.*

For m≥1, t\_m′ is the displayed finite polynomial with nonnegative coefficients in t\_1,…,t\_(m+1).



$$`t_m'=(2m+5)t_{m+1}
  +3\sum_{\ell=2}^{m+1}\frac1{\ell!}
       \sum_{\substack{i_1+\cdots+i_\ell=m+1\\ i_j\ge1}}
          t_{i_1}\cdots t_{i_\ell}.`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Every complex Y with norm<y0 and every integer m>=1; all literal ordered positive compositions and factorial coefficients retained. The original full type is preserved; all result bounds and ordinary auxiliary data are proved, not added as assumptions. The complete source producer is admission-free. Common actual DM/WP realization remains a separate explicit boundary.
:::

:::proof "v5:eq:P7" (uses := "v5:eq:P1")

Its H kernel PDE yields the logarithmic differential equation; compare each positive z-degree.

:::

:::proposition "v5:claim:H0-positive-simple-zeros" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.initial_h_zero_product") (uses := "v5:def:bessel, v5:eq:P1")
%%%
source := { document := "paper-v5", spans := #[{ page := "111", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Initial H0 positive simple zero product", text := some { path := "source/arxiv-v5/appA-kernel-proofs.tex", startLine := 117, endLine := 129 } }] }
%%%

*Initial H0 positive simple zero product.*

The spherical-Bessel energy identity proves positive-real zeros and the derivative excludes multiplicity; its product gives t\_m(0)>0.



At $`Y=0`,

$$`H_0(z)=3\frac{\sin\sqrt{2z}-\sqrt{2z}\cos\sqrt{2z}}
                    {(\sqrt{2z})^3}.`

 Its zeros $`\rho_j` are positive real. For a direct proof, a nonzero root $`t`
of $`\sin t-t\cos t` gives the regular function $`u(s)=j_1(ts)`,
satisfying $`(s^2u')'+(t^2s^2-2)u=0` and $`u(1)=0`. Integration
against $`\bar u` shows

$$`t^2\int_0^1s^2|u|^2\,\mathrm{d}s
   =\int_0^1(s^2|u'|^2+2|u|^2)\,\mathrm{d}s>0.`

 Here $`j_1(w)=\sin w/w^2-\cos w/w` is regular at zero. The root is
simple because $`(\sin t-t\cos t)'=t\sin t` does not vanish at a
nonzero root. The order-$`1/2` product therefore gives
$`t_m(0)=m^{-1}\sum_j\rho_j^{-m}>0`.

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The original entire initial H0 formula, ordered exhaustive positive real simple zeros, unconditional genus-zero product, and ALL m>=1 reciprocal power sums with exact m normalization and strict positivity. The original full type is preserved; all result bounds and ordinary auxiliary data are proved, not added as assumptions. The complete source producer is admission-free. Common actual DM/WP realization remains a separate explicit boundary.
:::

:::proof "v5:claim:H0-positive-simple-zeros" (uses := "v5:ext:hadamard-order-half")

After the spherical-Bessel energy identity and derivative test give positive simple zeros, factor H0 to obtain t\_m(0)>0.

:::

:::proposition "v5:eq:P8" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.k_logarithm_positive_recurrence") (uses := "v5:def:bessel, v5:eq:P1")
%%%
source := { document := "paper-v5", spans := #[{ page := "112", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:P8", citation := "B.4 — Positive differential recurrence for K logarithms", text := some { path := "source/arxiv-v5/appA-kernel-proofs.tex", startLine := 142, endLine := 147 } }] }
%%%

*B.4 — Positive differential recurrence for K logarithms.*

For m≥1 the analogous s\_m recurrence has coefficients 2m+3 and nonnegative finite product terms.



$$`s_m'=(2m+3)s_{m+1}
  +\sum_{\ell=2}^{m+1}\frac1{\ell!}
       \sum_{\substack{i_1+\cdots+i_\ell=m+1\\ i_j\ge1}}
           s_{i_1}\cdots s_{i_\ell}.`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Every complex Y with norm<y0 and every integer m>=1; all literal ordered positive compositions and factorial coefficients retained. The original full type is preserved; all result bounds and ordinary auxiliary data are proved, not added as assumptions. The complete source producer is admission-free. Common actual DM/WP realization remains a separate explicit boundary.
:::

:::proof "v5:eq:P8" (uses := "v5:eq:P1")

The K kernel PDE yields the corresponding finite positive differential recurrence.

:::

:::proposition "v5:claim:stationary-root-branch" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.stationary_root, WP.Analysis.T_analyticAt_interior, WP.Analysis.T_deriv_neg_interior, WP.Analysis.T_deriv_lower_interior, WP.Analysis.T_second_deriv_pos_interior, WP.T_zero_value, WP.T_tendsto_critical") (uses := "v5:def:bessel, v5:eq:SP1")
%%%
source := { document := "paper-v5", spans := #[{ page := "112", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Actual stationary root branch and derivative bounds", text := some { path := "source/arxiv-v5/appA-kernel-proofs.tex", startLine := 165, endLine := 190 } }] }
%%%

*Actual stationary root branch and derivative bounds.*

Q is strictly decreasing in T; the endpoint signs and nonzero Q\_T give the unique root and analytic branch, −1≤T′<0 and T″>0.



Part (i): the root $`T`.
Normalize the left side of {bpref "v5:eq:SP1"}[equation 1.2] by $`2\sqrt{T-Y}`. Its root equation
becomes

$$`Q(Y,T)=\int_0^1X'(T(1-s^2)+Ys^2)\,\mathrm{d}s=0.`

 It is strictly decreasing in $`T`. At $`T=y_0` it is positive when
$`Y<y_0`. The series and the beta integral give the Sonine identity

$$`\int_0^T\frac{X'(v)}{\sqrt{T-v}}\,\mathrm{d}v
       =\sin(2\sqrt T).`

 At $`T_0=\pi^2/4`, the full integral is zero, and removing $`[0,Y]`
makes it negative when $`Y>0`. Since $`Q>0` for $`T\le y_0` and
$`Q` is strictly decreasing in $`T`, this proves existence and
uniqueness of the root of {bpref "v5:eq:SP1"}[equation 1.2] in $`(y_0,\pi^2/4]`, including
$`T(0)=T_0`. The derivative $`Q_T` never vanishes
there, so the implicit function theorem gives analyticity. Also
$`T'<0`, and $`T\to y_0` as $`Y\to y_0`.

Twice differentiating {bpref "v5:eq:SP8"}[equation B.5], with $`v=T(1-s^2)+Ys^2`, gives

$$`T''(Y)=
 -\frac{\int_0^1X'''(v)[T'(1-s^2)+s^2]^2\,\mathrm{d}s}
        {\int_0^1X''(v)(1-s^2)\,\mathrm{d}s}>0.`

 At $`(Y,T)=(0,T_0)`, {bpref "v5:eq:SP9"}[equation B.6] gives $`Q_T=-1/(2T_0)`, and
differentiation of the lower limit $`Y` in
$`\int_Y^TX'(v)(T-v)^{-1/2}\,\mathrm dv=2\sqrt{T-Y}\,Q` gives
$`Q_Y=-X'(0)/(2T_0)=-1/(2T_0)`; hence $`T'(0)=-1`. Consequently $`-1\le T'<0`.

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:claim:stationary-root-branch" (uses := "v5:claim:X-signs-and-first-zero-bound, v5:eq:SP8, v5:eq:SP9, v5:ext:analytic-implicit")

Signs X″<0 and X‴>0 give strict Q\_T<0, T″>0 and endpoint signs. The normalized Q equation is the actual branch equation. The upper endpoint pi²/4 has nonpositive root residual and computes T′(0)=−1. The nonzero Q\_T yields compatible analytic root branches after global uniqueness is shown.

:::

:::proposition "v5:eq:SP8" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Analysis.stationaryQProd, WP.Analysis.stationaryQ_real_integral, WP.Analysis.T_root_on_stationaryParameterDomain") (uses := "v5:def:bessel, v5:eq:SP1")
%%%
source := { document := "paper-v5", spans := #[{ page := "112", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:SP8", citation := "B.5 — Normalized stationary root equation", text := some { path := "source/arxiv-v5/appA-kernel-proofs.tex", startLine := 167, endLine := 170 } }] }
%%%

*B.5 — Normalized stationary root equation.*

The actual stationary root solves Q(Y,T)=∫\_0^1 X′(T(1−s²)+Ys²)ds=0.



$$`Q(Y,T)=\int_0^1X'(T(1-s^2)+Ys^2)\,\mathrm{d}s=0.`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses.
:::

:::proof "v5:eq:SP8" (uses := "v5:eq:SP1")

The change of variable v=T−(T−Y)s² divides the actual stationary equation by 2sqrt(T−Y).

:::

:::proposition "v5:eq:SP9" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.sonine_nonnegative") (uses := "v5:def:bessel, v5:eq:SP1")
%%%
source := { document := "paper-v5", spans := #[{ page := "112", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:SP9", citation := "B.6 — Sonine integral in this normalization", text := some { path := "source/arxiv-v5/appA-kernel-proofs.tex", startLine := 171, endLine := 175 } }] }
%%%

*B.6 — Sonine integral in this normalization.*

For T≥0 the Abel integral of X′ equals sin(2√T), derived from its factorial series and beta integration.



$$`\int_0^T\frac{X'(v)}{\sqrt{T-v}}\,\mathrm{d}v
       =\sin(2\sqrt T).`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* The Sonine formula holds for every nonnegative upper endpoint, including zero.
:::

:::proof "v5:eq:SP9" (uses := "v5:def:bessel, v5:ext:beta-integral")

Integrate the factorial series term by term. The Abel integral beta factors sum to sin(2sqrt(T)).

:::

:::proposition "v5:eq:SP10" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.action_centered_identity") (uses := "v5:def:bessel, v5:eq:SP1, v5:eq:SP2")
%%%
source := { document := "paper-v5", spans := #[{ page := "112", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:SP10", citation := "B.7 — Positive action identity", text := some { path := "source/arxiv-v5/appA-kernel-proofs.tex", startLine := 193, endLine := 197 } }] }
%%%

*B.7 — Positive action identity.*

At the stationary root I equals the integral with factor y0−v, whose integrand is nonnegative and not identically zero.



$$`I(Y)=\int_Y^T
 \frac{X'(v)(y_0-v)}{\sqrt{T-v}}\,\mathrm{d}v>0.`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* The centered Abel representation runs from the lower endpoint to the selected root. Strict positivity is included for every parameter below the critical point.
:::

:::proof "v5:eq:SP10" (uses := "v5:claim:X-signs-and-first-zero-bound, v5:eq:SP1")

Subtract (T−y0) times the stationary zero integral from the action integral. X′ decreases through zero at y0, making X′(v)(y0−v) nonnegative and nontrivial.

:::

:::proposition "v5:eq:SP12" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.Foundations.density_derivative_comparison") (uses := "v5:def:bessel, v5:eq:SP1, v5:eq:SP2")
%%%
source := { document := "paper-v5", spans := #[{ page := "113", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:SP12", citation := "B.8 — Strict monotonicity of the density coordinate", text := some { path := "source/arxiv-v5/appA-kernel-proofs.tex", startLine := 207, endLine := 212 } }] }
%%%

*B.8 — Strict monotonicity of the density coordinate.*

At the actual branch, Q2>0, J′=(1−T′)Q2≤2X′/3 and beta′≥X′/(3J)>0.



$$`J'=(1-T')Q_2\le\frac23X'(Y),
 \qquad
 \beta'=\frac{X'J-XJ'}{J^2}\ge\frac{X'}{3J}>0.`

*Parameters and scope.* Y is the real physical parameter unless a complex disk is explicitly stated; z,w are complex kernel variables. r=r(Y),Delta=T−Y,I,lambda,Psi,J,beta have their actual source definitions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The functions and finite state operations are their actual existing or explicit mathematical definitions. Generic classical statements supply no paper-specific application hypotheses. The complete original head is now proved with standard Lean axioms; original types and definitions are kernel-preserved. Actual stationary objects on every Y in Ico 0 y₀, including zero.
:::

:::proof "v5:eq:SP12" (uses := "v5:claim:stationary-root-branch, v5:eq:SP11, v5:eq:SP8")

The increasing s-integrand has zero mean, forcing its s² moment Q2>0. The bound −1≤T′<0 yields J′≤2a/3. The exact J expression and beta=X/J turn the derivative bound into beta′≥a/(3J)>0.

:::
