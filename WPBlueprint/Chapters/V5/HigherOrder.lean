import Papers.WP.Proof.AlgebraicGeometry.ActualJointPathWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualJointStrictStrata
import Papers.WP.Proof.Spectral.ActualJointHierarchyBounds
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCoefficientControls
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointExpansionLaws
import Papers.WP.Proof.HigherOrder.V5ActualAppCInputs
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFourierAndEndpoints
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPrimitiveAndGevrey
import Papers.WP.Proof.Statements
import Papers.WP.Proof.External.GammaLaplace
import Papers.WP.Proof.External.GammaLaplaceDefinition
import Papers.WP.Proof.HigherOrder.Endpoint
import Papers.WP.Proof.HigherOrder.EndpointFormal
import Papers.WP.Proof.HigherOrder.FiniteRemainderAlgebra
import Papers.WP.Proof.HigherOrder.FiniteSeries
import Papers.WP.Proof.HigherOrder.MajorantDefinitions
import Papers.WP.Proof.HigherOrder.PainleveJumpDefinitions
import Papers.WP.Proof.HigherOrder.PainleveJumpGevrey
import Papers.WP.Proof.HigherOrder.PureEndpoint
import Papers.WP.Proof.HigherOrder.SecondCoefficientCoherence
import Papers.WP.Proof.HigherOrder.SecondProfile
import Papers.WP.Proof.HigherOrder.SecondProfileGrowth
import Papers.WP.Proof.HigherOrder.Triangular
import Papers.WP.Proof.HigherOrder.V5CanonicalCoefficientBounds
import Papers.WP.Proof.HigherOrder.V5MarkedCoefficientExtension
import Papers.WP.Proof.HigherOrder.V5StrictStratificationDefinitions
import Papers.WP.Proof.Marked.AllMarkingGammaEnvelope
import Papers.WP.Proof.Marked.LinearMarkingTailTheorem
import Papers.WP.Proof.Statements.CoefficientBounds
import Papers.WP.Proof.Statements.CoefficientBoundsTarget
import Papers.WP.Proof.Statements.Coefficients
import Papers.WP.Proof.Statements.FirstCorrection
import Papers.WP.Proof.Statements.GrowingMarkingFirstOrder
import Papers.WP.Proof.Statements.Majorant
import Papers.WP.Proof.Statements.RecursiveExpansions
import Papers.WP.Proof.Statements.SecondProfile
import Papers.WP.Proof.Statements.TopologyTails
import Papers.WP.Proof.Statements.UniformRecursiveExpansionsTarget
import Papers.WP.Proof.Statements.V5.HigherOrder.ConsequenceStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.EndpointStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.GevreyOneStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.IntermediateStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.NumericalStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.FourCoefficientMajorantDefinitions
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.FourCoefficientMajorantStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.FourRemainderMajorantDefinitions
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.FourRemainderMajorantStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.KernelWeightStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining2.PathSumDefinitions
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining2.PathSumStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Repr.StrictStratificationStatements
import Verso
import VersoManual
import VersoBlueprint

/-! Generated v5 mathematical Blueprint chapter; see audit/v5/targets.json. -/

open Verso.Genre Verso.Genre.Manual Informal

set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.style.emptyLine false

#doc (Manual) "v5: Higher-order expansions and Gevrey bounds" =>

# v5: Higher-order expansions and Gevrey bounds

Source: paper v5. Informal statements and proof outlines below do not constitute checked Lean proofs.

:::definition "v5:eq:ST13" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.HigherOrder.firstEndpointConstant, WP.HigherOrder.firstMarkedCorrection") (uses := "v5:claim:transport-correction")
%%%
source := { document := "paper-v5", spans := #[{ page := "43", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:ST13", citation := "8.1 — First marked correction as a bounded transport integral", text := some { path := "source/arxiv-v5/08-higher-order.tex", startLine := 33, endLine := 38 } }] }
%%%

*8.1 — First marked correction as a bounded transport integral.*

Accordingly, define
$$`t_p=\frac{-2p^2+12p-11}{20},\qquad
 \mathcal L_p(Y)=t_p-\int_Y^{y_0}\frac{\gamma_p(v)}{A(v)r(v)}\,\mathrm{d}v.`

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:eq:ST13"

Definition with tp=(−2p²+12p−11)/20.

:::

:::theorem "v5:thm:first-correction" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.HigherOrder.first_correction, WP.HigherOrder.markedCoefficient_one_eq_firstMarkedCorrection, WP.HigherOrder.actual_first_correction") (uses := "v5:eq:PF3, v5:eq:ST13")
%%%
source := { document := "paper-v5", spans := #[{ page := "43", pdf := some { path := "source/paper-v5.pdf" }, anchor := "thm:first-correction", citation := "8.1 — Uniform marked first correction", text := some { path := "source/arxiv-v5/08-higher-order.tex", startLine := 40, endLine := 49 } }] }
%%%

*8.1 — Uniform marked first correction.*

For every fixed $`p\ge1`, uniformly for $`0\le Y<y_0`,
$$`\Phi_g^{(p)}(X(Y))=\frac{\mathcal J_{g,p}(Y)}\pi
 \left\{1+\frac{\mathcal L_p(Y)}h+
            O_p\!\left(\frac{\log(g+1)}{g^2}\right)\right\}.`
In particular the leading relative error is $`O_p(g^{-1})`.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* For every fixed positive marking number the realized marked function has a uniform remainder bounded by C log(g+1) divided by g squared, and the first coefficient is the stated correction.
:::

:::proof "v5:thm:first-correction" (uses := "v5:claim:endpoint-first-correction, v5:claim:transport-correction, v5:eq:PF15, v5:eq:PF16")

Use second profile, finite gamma formula and endpoint first correction; integrate down from y0−h^-3, with positive homogeneous control in the terminal strip.

:::

:::theorem "v5:thm:full-expansion" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.full_marked_expansion, WP.V5.Task2.HigherOrder.actual_full_marked_expansion") (uses := "v5:def:finite-marked-correction-coefficients, v5:eq:PF3")
%%%
source := { document := "paper-v5", spans := #[{ page := "43", pdf := some { path := "source/paper-v5.pdf" }, anchor := "thm:full-expansion", citation := "8.2 — Complete uniform marked expansion", text := some { path := "source/arxiv-v5/08-higher-order.tex", startLine := 88, endLine := 104 } }] }
%%%

*8.2 — Complete uniform marked expansion.*

For each fixed $`p\ge1` there are $`C_p,\mathfrak B_p,c_p,h_p>0` such that,
for $`h=2g-2+p\ge h_p` and $`0\le K\le c_ph`,
$$`\sup_{0\le Y<y_0}\left|
 \frac{\pi\Phi_g^{(p)}(X(Y))}{\mathcal J_{g,p}(Y)}
       -\sum_{j=0}^K\frac{\mathcal L_{p,j}(Y)}{h^j}\right|
 \le\frac{C_p\mathfrak B_p^{K+1}(K+1)!}{h^{K+1}},
 \qquad \mathcal L_{p,0}=1.`
The coefficients are specified by the finite rules and integrals of
Appendix Result D, and have the Gevrey-1 norms stated above on
one complex neighborhood of $`[0,y_0]`. The same error bound on the real parameter interval holds for $`\log(\pi\Phi_g^{(p)}/\mathcal J_{g,p})`, with coefficients $`a_{p,j}` and zero constant term. A sufficiently small linear-order
truncation has error $`O_p(\mathrm{e}^{-a_ph})`; no convergence of
the infinite series is required. On one common complex neighborhood of $`[0,y_0]`, $`\|a_{p,j}\|+\|\mathcal L_{p,j}\|\le C_p\mathfrak B_p^jj!`.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The two normalized expansions have a common Gevrey bound, a uniform truncation range and an exponential error at linear truncation for each fixed positive marking count.
:::

:::proof "v5:thm:full-expansion" (uses := "v5:claim:endpoint-vanishing, v5:claim:gevrey-remainders, v5:eq:FE11, v5:eq:PF15, v5:eq:PF16, v5:ext:cauchy-coefficient, v5:rev:lem:endpoint-gevrey")

Use true Gevrey scalar remainders and independent endpoint Gevrey normalization, integrate the logarithmic derivative retaining K+3 orders, match at distance h^-K-2 and exponentiate the finite polynomial.

:::

:::definition "v5:def:second-profile-coefficient" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.HigherOrder.alpha, WP.HigherOrder.tailWeight, WP.HigherOrder.secondIncrement, WP.HigherOrder.secondProfile, WP.HigherOrder.secondIncrement_abs_uniform, WP.HigherOrder.secondProfile_abs_uniform, WP.HigherOrder.second_merger_front_summable, WP.HigherOrder.second_handle_front_summable") (uses := "v5:eq:H2, v5:eq:PF5, v5:eq:PF7")
%%%
source := { document := "paper-v5", spans := #[{ page := "116", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Adjacent rule for the second degree correction", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 43, endLine := 76 } }] }
%%%

*Adjacent rule for the second degree correction.*

Put $`\alpha_p=A((p-3)\Theta+2M_1+2p-3)` and $`\mathcal T_j=\sum_{\ell\ge\max(0,j)}w_\ell`. Define the adjacent expression $`B_{p,i}(\mathbf d)` by the exact three-term formula ST2 in the source: merger and nonseparating first-order child profiles, plus the two loss-two sphere/torus contributions. The first line is absent for $`p=1`. Starting with $`e_p(\mathbf0)=0`, define $`e_p(\mathbf d+\mathbf e_i)-e_p(\mathbf d)=-B_{p,i}(\mathbf d)` along a fixed coordinate path. The sums are absolutely convergent and $`B_{p,i}=O_p((D+1)^3)`, $`e_p=O_p((D+1)^4)`. Path independence is a separate assertion of the second-profile lemma.
For the exact rule, $`t=d_i` and z counts the zero entries among the other p−1 markings. The merger child has degree $`t+d_j+\ell-1`, and the nonseparating child replaces the pivot by $`u,v` with $`u+v=t+\ell-2`.
$$`\alpha_p=A\{(p-3)\Theta+2M_1+2p-3\},\qquad
 \mathcal T_j=\sum_{\ell\ge\max(0,j)}w_\ell.`

$$`\begin{split}
 B_{p,i}(\mathbf d)={}&
 A\sum_{j\ne i}(2d_j+1)
 \sum_{\ell\ge\max(0,1-t-d_j)}w_\ell
 [1-\beta_{p-1}-\delta_{p-1}(\mathbf d^{ij,\ell})]\\
 &+2A\sum_{\ell\ge\max(0,2-t)}w_\ell
 \sum_{\substack{u+v=t+\ell-2\\u,v\ge0}}
 [1-\beta_{p+1}-\alpha_p-\delta_{p+1}(\mathbf d^{i;u,v})]\\
 &+A^2\left\{\left[\binom z2+\frac{\theta_1}2\right]
                    \mathcal T_{2-t}+\frac12\mathcal T_{3-t}\right\}.
\end{split}`

$$`e_p(\mathbf0)=0,\qquad
 e_p(\mathbf d+\mathbf e_i)-e_p(\mathbf d)=-B_{p,i}(\mathbf d).`

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:def:second-profile-coefficient"

Define alpha\_p, kernel tails, Bp,i and a chosen coordinate-path primitive ep. Path independence is proved later by asymptotic uniqueness.

:::

:::lemma_ "v5:lem:second-profile" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.second_profile, WP.HigherOrder.second_profile_path_independent, WP.actual_second_profile, WP.HigherOrder.actual_second_profile_path_independent") (uses := "v5:def:second-profile-coefficient")
%%%
source := { document := "paper-v5", spans := #[{ page := "117", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:second-profile", citation := "D.1 — Second profile correction", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 78, endLine := 87 } }] }
%%%

*D.1 — Second profile correction.*

For fixed $`p\ge1`, uniformly in $`Y` and $`D\le h^{1/8}`,
$$`c_{g,p}(\mathbf d)=1-\frac{\delta_p(\mathbf d)}h
       +\frac{e_p(\mathbf d)}{h^2}
       +O_p\!\left(\frac{(D+1)^6}{h^3}\right).`
The function $`e_p` is independent of the chosen path.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The degree sum may equal the eighth root of the complexity. The sixth-power remainder is uniform on the closed interval and the increment sums agree for paths with the same endpoints. The application fixes the intersection theory to the joint WP construction.
:::

:::proof "v5:lem:second-profile" (uses := "v5:claim:second-order-recursion-prefactors, v5:eq:H9, v5:eq:PF5, v5:eq:PF7, v5:eq:TL16, v5:eq:TL19")

First expand the genus exchange and two adjacent prefactors through h^-2. Retain exactly the stable smaller components (0,2) and (1,0), bound the remaining types by O(h^-3), truncate kernel degrees at h^1/8, sum increments, and use asymptotic uniqueness for path independence.

:::

:::lemma_ "v5:claim:second-order-recursion-prefactors" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.second_order_prefactors, WP.V5.Task2.HigherOrder.actual_second_order_prefactors") (uses := "v5:def:second-profile-coefficient")
%%%
source := { document := "paper-v5", spans := #[{ page := "117", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Fixed-marking first genus correction and adjacent prefactors", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 89, endLine := 117 } }] }
%%%

*Fixed-marking first genus correction and adjacent prefactors.*

For every fixed $`p\ge1`, uniformly in $`Y\in[0,y_0]`, with $`h=2g-2+p` and $`\alpha_p=A((p-3)\Theta+2M_1+2p-3)`, $`W_{g-1,p+2}/W_{g,p}=1-\alpha_p/h+O_p(h^{-2})`. The same genus formula extends to p=0 by the source descent. The adjacent prefactors satisfy $`W_{g,p-1}/W_{g,p}=(A/h)(1+(1-\beta_{p-1})/h)+O_p(h^{-3})` for $`p\ge2`, and $`2W_{g-1,p+1}/W_{g,p}=(2A/h)(1+(1-\beta_{p+1}-\alpha_p)/h)+O_p(h^{-3})` for $`p\ge1`. Both child complexities are h−1; these exact shifts account for the two +1 constants.

*Parameters and scope.* All symbols refer to the exact actual normalized objects in the source; the statement specifies its fixed and varying parameters. Constants and thresholds precede all uniformly controlled parameters; allowed dependencies on a fixed marking count or fixed order are stated explicitly.

*Formalization boundary.* Both genus-exchange ratios use the same marked volumes and the stated shifts in the number of markings. Their second-order coefficients and uniform cubic remainder hold on the closed interval.
:::

:::proof "v5:claim:second-order-recursion-prefactors" (uses := "v5:eq:PF5, v5:eq:PF7, v5:eq:TL14, v5:eq:TL19")

Keep the two genus-zero three-marking contributions in KdV; all other genus-zero terms lose at least two cusp factors and the positive-genus part is O\_p(h^-2). Insert the first profile and use the fixed cusp first correction. Descend p=1 (and optionally0) using the exact adjacent cusp ratio identity, then expand the two child prefactors.

:::

:::proposition "v5:claim:transport-correction" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.second_transport, WP.V5.Task2.HigherOrder.actual_second_transport")
%%%
source := { document := "paper-v5", spans := #[{ page := "118", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Finite transport coefficient and removable critical division", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 198, endLine := 294 } }] }
%%%

*Finite transport coefficient and removable critical division.*

For fixed $`p\ge1`, set $`E_p=\sum_{d\ge1}b_d e_{p+1}(d,0^p)` and $`\gamma_p=\beta_p^2-\beta_p-E_p/A`. Uniformly for $`0\le Y<y_0`, $`d\log\Phi_g^{(p)}(X(Y))/dY=(h+\beta_p+\gamma_p/h+O_p(h^{-2}))/(Ar)`. The coefficient is a finite combination of kernel moments: $`\gamma_p=\beta_p^2-\beta_p+(\Sigma_b+\Delta_0A+\Delta_1(A-b_1)+\Delta_2(A-b_1-b_2))/A`, with the explicit moment quantities ST9–ST11. These extend analytically through $`Y=y_0`, and $`\gamma_p(y_0)=0`, $`\gamma_p(Y)=O_p(y_0-Y)`, so $`\gamma_p/(Ar)` is bounded and analytic at the endpoint. The exact endpoint inverse-cusp identity is $`A W_{g,p+1}/(hW_{g,p})=1-p/(5h)`.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The second transport identity has the required endpoint cancellation, an analytic bounded quotient and the exact adjacent marking ratio at the critical point.
:::

:::proof "v5:claim:transport-correction" (uses := "v5:eq:PF14, v5:eq:TL12, v5:eq:TL13, v5:lem:second-profile")

Sum the second profile against b\_d in the dilaton child of complexity h+1, re-expand/invert, evaluate the one-coordinate path by finitely many kernel moments up to degree four, and compute the critical values to obtain gamma\_p(y0)=0.

:::

:::proposition "v5:claim:endpoint-first-correction" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.exact_endpoint_limit, WP.V5.Task2.HigherOrder.endpoint_first_correction, WP.V5.Task2.HigherOrder.actual_exact_endpoint_limit, WP.V5.Task2.HigherOrder.actual_endpoint_first_correction")
%%%
source := { document := "paper-v5", spans := #[{ page := "119", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Independent first endpoint corrections and matching constant", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 313, endLine := 346 } }, { citation := "Source convention or proof step — Independent first endpoint corrections and matching constant", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1335, endLine := 1360 } }, { citation := "Source convention or proof step — Independent first endpoint corrections and matching constant", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1560, endLine := 1594 } }] }
%%%

*Independent first endpoint corrections and matching constant.*

For fixed $`p\ge1` and $`h=2g-2+p`, the independent endpoint calculations give $`\pi C_g(2^{3g-3})=1-2/(9g)+O(g^{-2})` and $`\pi C_g(0^p,2^m)=1+(p(5-p)/15-4/9)/h+O_p(h^{-2})`. With $`A_*=2/15` and $`v=15/4`, the critical harmonic coefficient divided by $`\Gamma(h)4^{-g}A_*^{-h}/\sqrt{2\pi hv}` equals $`1+(-p^2/30+4p/15-19/180)/h+O_p(h^{-2})`. Consequently $`\lim_{Y\uparrow y_0}\pi\Phi_g^{(p)}(X(Y))/\mathcal J_{g,p}(Y)=1+t_p/h+O_p(h^{-2})`, where $`t_p=(-2p^2+12p-11)/20`. The source directly derives the Painlevé one-instanton coefficient $`v_1=-1/8`.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The endpoint limit and the first correction on the same theory give the normalized pure coefficient and the marked endpoint with a quadratic remainder, including the Painlevé normalization.
:::

:::proof "v5:claim:endpoint-first-correction" (uses := "v5:eq:FE14, v5:eq:PF12, v5:eq:PF13, v5:ext:iz, v5:ext:painleve-fixed-order, v5:ext:stirling-fixed-order")

Use the Painleve jump first coefficient v1=−1/8 to derive d1=−2/9 independently of transport. Expand the exact string/dilaton insertion product and the negative-binomial coefficient by Stirling; combine to get tp.

:::

:::definition "v5:def:formal-hierarchy" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.HigherOrder.profileCoefficient, WP.HigherOrder.cuspCoefficient, WP.HigherOrder.genusCoefficient, WP.HigherOrder.formalProfile, WP.HigherOrder.formalCusp, WP.HigherOrder.formalGenus, WP.HigherOrder.complexityShift, WP.cuspCorrection, WP.genusCorrection") (uses := "v5:def:second-profile-coefficient, v5:eq:H9, v5:eq:TL12, v5:eq:TL14")
%%%
source := { document := "paper-v5", spans := #[{ page := "120", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Finite triangular inverse-complexity coefficient rules", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 370, endLine := 461 } }] }
%%%

*Finite triangular inverse-complexity coefficient rules.*

For $`p\ge1`, define formal coefficients by $`\mathsf P_p(\mathbf d;t)=\sum_{j\ge0}e_{p,j}(\mathbf d)t^j` and exact scalar quantities $`\mathsf C_p(h)=(h/A)W_{g,p}/W_{g,p+1}`, $`\mathsf G_p(h)=W_{g-1,p+2}/W_{g,p}`. Their constant terms are1, $`e_{p,1}=-\delta_p`, $`e_{p,2}=e_p`. At each finite order, use the exact merger/nonseparating rules FE3, bounded-component split FE4, coordinate difference and dilaton sum FE5, then KdV and descent FE6, retaining the complexity substitution $`t\mapsto t/(1-ct)`. For split loss $`r_*=2j+s`, the exact complementary ratio factors into $`r_*` cusp factors and $`j` unchanged-complexity genus factors as FE2. The descent identity is $`\mathsf G_p(h)=\mathsf G_{p+1}(h+1)\mathsf C_{p+2}(h)/\mathsf C_p(h)`; its shift is retained. Only finite truncations are defined, not convergent infinite inverse-genus series. The formulas FE2–FE6 are included verbatim in statementTex.
Here $`\mathcal W_{j,q}=4^j\overline U_{j,q}` is the exact bounded-component amplitude, and the child tuples and I,J are the merger, nonseparating and complementary label tuples specified in these rules.
$$`\begin{split}
 \frac{W_{g-j,p-s}}{W_{g,p}}
 ={}&\prod_{a=0}^{r_*-1}
   \frac{A\mathsf C_{p-s+a}(h-r_*+a)}{h-r_*+a}
      \prod_{b=0}^{j-1}\mathsf G_{p+2b}(h),\\
 \mathsf R_{p;j,s}(t)
 ={}&(At)^{r_*}\prod_{a=0}^{r_*-1}
 \frac{\mathsf C_{p-s+a}(t/(1-(r_*-a)t))}{1-(r_*-a)t}
       \prod_{b=0}^{j-1}\mathsf G_{p+2b}(t).
\end{split}`

$$`\begin{split}
 \mathsf A_{p,i}={}&\frac{At}{1-t}\mathsf C_{p-1}\!\left(\frac t{1-t}\right)
 \sum_{j\ne i}(2d_j+1)
 \sum_{\ell\ge\max(0,1-d_i-d_j)}w_\ell
 \mathsf P_{p-1}\!\left(\mathbf d^{ij,\ell};\frac t{1-t}\right),\\
 \mathsf N_{p,i}={}&\frac{2At}{1-t}\mathsf C_{p+1}\!\left(\frac t{1-t}\right)
 \mathsf G_p(t)\sum_{\ell\ge\max(0,2-d_i)}w_\ell
 \sum_{u+v=d_i+\ell-2}\mathsf P_{p+1}\!\left(\mathbf d^{i;u,v};\frac t{1-t}\right).
\end{split}`

$$`\mathsf S_{p,i}=
 \sum_{\substack{j\ge0,\ I\subset\{1,\ldots,p\}\setminus\{i\}\\
        s=|I|,\ (j,s+1)\text{ stable}\\2\le2j+s\le K}}
 \mathsf R_{p;j,s}(t)\sum_{\ell\ge0}w_\ell
 \sum_{u+v=d_i+\ell-2}
 \mathcal W_{j,s+1}(u,\mathbf d_I)
 \mathsf P_{p-s}\!\left(v,\mathbf d_J;\frac t{1-(2j+s)t}\right),`

$$`\begin{split}
 e_{p,K}(\mathbf0)&=0,\\
 e_{p,K}(\mathbf d+\mathbf e_i)-e_{p,K}(\mathbf d)
   &=-[t^K](\mathsf A_{p,i}+\mathsf N_{p,i}+\mathsf S_{p,i}),\\
 \mathsf C_p(t)&=\frac1A\sum_{d\ge1}b_d
       \mathsf P_{p+1}\!\left(d,0^p;\frac t{1+t}\right).
 \end{split}`

$$`\begin{split}
 \mathsf G_p(t)={}&\mathsf P_p(\mathbf e_1;t)
 -3\sum_{\substack{0\le s\le p-2,\ j\ge0\\
             (j,s+2)\text{ stable}\\1\le2j+s\le K}}
  \binom{p-2}s\mathcal W_{j,s+2}(\mathbf0)\mathsf R_{p;j,s}(t),\\
 \mathsf G_p(h)&=\mathsf G_{p+1}(h+1)
                   \mathsf C_{p+2}(h)/\mathsf C_p(h).
\end{split}`

*Parameters and scope.* p≥1, nonnegative degree tuple d, h=2g−2+p. e\_p,0=C\_p,0=G\_p,0=1; e\_p,1=−delta\_p, e\_p,2=ep. At retained loss r\*=2j+s only 2≤r\*≤K occurs in profile splits and 1≤r\*≤K in KdV. Exact bounded amplitudes use original stable dimension cutoffs. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:def:formal-hierarchy"

Construct orders K≥1 in the stage order profile, cusp, genus p≥2, descent to p=1. Every formal operation is finite order; complexity shifts use t/(1−ct). Retain the exact h+1 descent shift.

:::

:::lemma_ "v5:lem:majorant" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.analytic_majorant, WP.formalFixedPoint, WP.positiveLift, WP.substitutionCoeff")
%%%
source := { document := "paper-v5", spans := #[{ page := "121", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:majorant", citation := "D.2 — Analytic majorants", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 470, endLine := 481 } }] }
%%%

*D.2 — Analytic majorants.*

Let $`\Phi=(\Phi_1,\ldots,\Phi_m)` be power series in
$`(t,\mathsf v_1,\ldots,\mathsf v_m)` with nonnegative coefficients, convergent near the
origin, such that $`\Phi(0,0)=0` and the matrix $`\partial_v\Phi(0,0)` is
strictly lower triangular. Then $`U=\Phi(t,U)` has a unique formal
solution with $`U(0)=0`. Its coefficients are nonnegative, and it
converges near $`t=0`. Let $`e_{i,j}\in[0,\infty]`, for $`1\le i\le m` and
$`j\ge1`, and put $`E_i=\sum_{j\ge1}e_{i,j}t^j`. If
$`e_{i,j}\le[t^j]\Phi_i(t,E)` for all $`i,j`, then
$`e_{i,j}\le[t^j]U_i`. In particular every $`e_{i,j}` is finite, and
$`e_{i,j}\le C\rho^{-j}` with $`C,\rho>0` depending only on $`\Phi`.

*Parameters and scope.* m is finite. Phi\_i are convergent multivariate power series with nonnegative real coefficients, Phi(0,0)=0 and strictly lower triangular d\_v Phi(0,0). e\_i,j are allowed values in \[0,infinity\], j≥1, satisfying coefficientwise supersolution inequalities. Constants depend only on Phi. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:lem:majorant" (uses := "v5:ext:analytic-implicit, v5:ext:cauchy-coefficient")

Order pairs (j,i) lexicographically. Every nonlinear or positive-t monomial uses lower order; remaining current-order terms have lower index because the Jacobian is strictly lower triangular. Induction gives positivity and domination, analytic implicit-function theorem gives convergence, Cauchy gives geometric coefficient bounds.

:::

:::proposition "v5:prop:hierarchy" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.uniform_recursive_expansions, WP.HigherOrder.UniformRecursiveExpansionsTarget, WP.joint_uniform_recursive_expansions") (uses := "v5:def:formal-hierarchy")
%%%
source := { document := "paper-v5", spans := #[{ page := "122", pdf := some { path := "source/paper-v5.pdf" }, anchor := "prop:hierarchy", citation := "D.3 — Uniform recursive expansions with polynomial weights", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 501, endLine := 526 } }] }
%%%

*D.3 — Uniform recursive expansions with polynomial weights.*

There are $`C,B,M>0` and one complex neighborhood $`\Omega` of
$`[0,y_0]` such that the preceding rules determine path-independent
holomorphic coefficients with
$$`\|e_{p,j}(\mathbf d)\|_\Omega\le CB^j(D+p+Mj)^{2j},\qquad
 \|\mathsf C_{p,j}\|_\Omega+\|\mathsf G_{p,j}\|_\Omega
       \le CB^j(p+Mj)^{2j}.`
For every stable state $`p\ge1`, $`h=2g-2+p\ge1`, every $`L\ge1`,
and every nonnegative degree tuple, uniformly for $`0\le Y\le y_0`,
$$`\begin{split}
 \left|c_{g,p}(\mathbf d)-\sum_{j<L}e_{p,j}(\mathbf d)h^{-j}\right|
       &\le CB^L(D+p+ML)^{2L}h^{-L},\\
 \left|\mathsf C_p(h)-\sum_{j<L}\mathsf C_{p,j}h^{-j}\right|
 +\left|\mathsf G_p(h)-\sum_{j<L}\mathsf G_{p,j}h^{-j}\right|
       &\le CB^L(p+ML)^{2L}h^{-L}.
 \end{split}`
Here $`D=\sum d_i`, $`\mathsf C_{p,j}=[t^j]\mathsf C_p(t)` and
$`\mathsf G_{p,j}=[t^j]\mathsf G_p(t)`; invalid-degree profiles and invalid genus numerators
are zero. For fixed $`p,j`, the rules use finitely many kernel moments,
low kernel coefficients and exact bounded-complexity amplitudes.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The uniform expansion theorem uses the common realized intersection theory. The target retains a single complex neighborhood, path independence, finite data dependence and uniform bounds at every truncation order.
:::

:::proof "v5:prop:hierarchy" (uses := "v5:claim:finite-product-remainders, v5:claim:polynomial-remainder-majorant, v5:lem:coefficient-bounds, v5:lem:first-order, v5:lem:tails, v5:rev:lem:stratification")

Formal coefficients come from the analytic majorant. For true errors split into S\_L²/h large and small. In the small region use exact finite product/inverse identities with exactly one unknown remainder per term, topological-tail forcing and a linear zero-constant majorant system. Uniqueness at a fixed tuple gives path independence; polynomial stratification gives finite kernel data.

:::

:::proposition "v5:claim:kernel-moment-bounds" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.Remaining.rationalShiftProduct, WP.V5.Task2.HigherOrder.Remaining.shiftExponent, WP.V5.Task2.HigherOrder.Remaining.kernel_moments_children_shifts_counts, WP.V5.Task2.HigherOrder.Remaining.actual_kernel_moments_children_shifts_counts")
%%%
source := { document := "paper-v5", spans := #[{ page := "122", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Common holomorphic disk, exponential kernel moments and child-weight counts", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 550, endLine := 638 } }] }
%%%

*Common holomorphic disk, exponential kernel moments and child-weight counts.*

There are one complex neighborhood $`\Omega` of $`[0,y_0]`, $`\rho>1` and $`C_0>0` such that $`|w_\ell(Y)|\le C_0\rho^{-\ell}`, $`|b_d(Y)|\le C_0\rho^{-d}` and $`A` is bounded above and away from0 on $`\Omega`. Every exact stable component of complexity $`r\ge1` satisfies $`|\mathcal W_{j,q}(\mathbf d)|\le C_0^r\Gamma(r)`. Fix integer $`M\ge2` with $`\mathrm e^{2/M}<\rho`, and use $`S_j=D+p+Mj` for profiles and $`S_j=p+Mj` for scalars. For $`0\le k\le2j`, the weighted kernel moment sums are bounded by $`C_1S_j^k` as in FE-moment; all child weights are at most $`S_j+\ell`, scalar shifted weights at most $`S_j`, and the dilaton/KdV exceptions at most $`S_j+d+1` and $`S_j+2`. Rational shifts are majorized after normalization by $`\mathrm e^t`, and split subset/Gamma counts by $`C_0^rS_j^r`.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The joint estimate controls the kernel moments, shifted products, child types and counting factors with one common neighborhood and constants. It retains the Gamma and factorial weights.
:::

:::proof "v5:claim:kernel-moment-bounds" (uses := "v5:claim:common-rescaled-analytic-disk, v5:ext:cauchy-coefficient, v5:lem:terminal")

Shrink one common parameter neighborhood once. Cauchy on |w|=1+eta gives rho>1 geometric bounds on w\_l and b\_d. The primitive majorant gives exact bounded-state Gamma estimates. Define S\_j weights, absorb degree shifts by e^\{2a/M\}, bound rational shifts coefficientwise by e^t, and count labels and stable dimensions.

:::

:::lemma_ "v5:lem:coefficient-bounds" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.coefficient_bounds, WP.HigherOrder.ComplexCanonical.CanonicalCoefficientBoundsTarget, WP.actual_coefficient_bounds") (uses := "v5:def:formal-hierarchy")
%%%
source := { document := "paper-v5", spans := #[{ page := "123", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:coefficient-bounds", citation := "D.4 — Polynomial weighted formal coefficient bounds", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 648, endLine := 658 } }] }
%%%

*D.4 — Polynomial weighted formal coefficient bounds.*

The rules Equation D.15--Equation D.18 determine coefficients
$`e_{p,j}(\mathbf d)`, $`\mathsf C_{p,j}` and $`\mathsf G_{p,j}` that are
holomorphic on $`\Omega`, and there are $`C,B_0` such that, on $`\Omega`, for
all $`p\ge1`, all degree tuples and all $`j\ge0`,
$$`|e_{p,j}(\mathbf d)|\le CB_0^{\,j}S_j^{2j},\qquad
 |\mathsf C_{p,j}|+|\mathsf G_{p,j}|\le CB_0^{\,j}S_j^{2j},`
with the weights Equation D.22.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The canonical target uses the recursively defined profile, cusp and genus families. The constants and complex domain precede the degree tuple and order. The application fixes the intersection theory to the joint WP construction.
:::

:::proof "v5:lem:coefficient-bounds" (uses := "v5:claim:kernel-moment-bounds, v5:claim:polynomial-coefficient-majorants, v5:lem:majorant")

Normalize profile and scalar coefficients by S\_j^(2j), apply the four child/moment/shift/count inequalities term by term, and compare the resulting E,C,H,G inequalities to the explicit analytic lower-triangular majorant system.

:::

:::lemma_ "v5:claim:polynomial-coefficient-majorants" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.Remaining.RSeries, WP.V5.Task2.HigherOrder.Remaining.FourRow, WP.V5.Task2.HigherOrder.Remaining.FourSeries, WP.V5.Task2.HigherOrder.Remaining.rawCoefficientSup, WP.V5.Task2.HigherOrder.Remaining.kernelNormInf, WP.V5.Task2.HigherOrder.Remaining.polynomialMomentConstant, WP.V5.Task2.HigherOrder.Remaining.PolynomialKernelControl, WP.V5.Task2.HigherOrder.Remaining.PolynomialMomentControl, WP.V5.Task2.HigherOrder.Remaining.RepresentsCoefficientSup, WP.V5.Task2.HigherOrder.Remaining.barGenus, WP.V5.Task2.HigherOrder.Remaining.formalExp, WP.V5.Task2.HigherOrder.Remaining.coefficientLoss, WP.V5.Task2.HigherOrder.Remaining.CoefficientFourInequalities, WP.V5.Task2.HigherOrder.Remaining.fourMajorantBase, WP.V5.Task2.HigherOrder.Remaining.CoefficientFourSystem, WP.V5.Task2.HigherOrder.Remaining.seriesValue, WP.V5.Task2.HigherOrder.Remaining.FourSeriesAnalyticNearZero, WP.V5.Task2.HigherOrder.Remaining.PolynomialCoefficientCertificate, WP.V5.Task2.HigherOrder.Remaining.polynomial_coefficient_four_majorants, WP.V5.Task2.HigherOrder.Remaining.actual_polynomial_coefficient_four_majorants") (uses := "v5:def:formal-hierarchy")
%%%
source := { document := "paper-v5", spans := #[{ page := "124", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Normalized polynomial coefficient inequalities and the analytic majorant system", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 660, endLine := 789 } }] }
%%%

*Normalized polynomial coefficient inequalities and the analytic majorant system.*

Use $`S_j=D+p+Mj` for profiles and $`S_j=p+Mj` for scalars. Let $`\varepsilon_j,\gamma_j,\eta_j,\zeta_j` be the suprema of $`|e_{p,j}|/S_j^{2j}`, $`|\mathsf C_{p,j}|/S_j^{2j}`, $`|\mathsf G_{p,j}|/S_j^{2j}` for p≥2 and for p=1, over all p, all degrees and $`Y\in\Omega`. Each zero-order value is1; use the corresponding series and $`\bar\eta_j=\max(\eta_j,\zeta_j)`. There exist $`b_i>0`, independent of j,p,D,Y, such that for every $`j\ge1`, $`\varepsilon_j\le[t^j]b_1\mathrm e^t\varepsilon(t)(t\gamma\bar\eta+\sum_{r\ge2}(b_1t)^r\gamma^{2r}\bar\eta^{2r})`, $`\gamma_j\le[t^j]b_2\mathrm e^t\varepsilon(t)` with $`b_2=C_1/\inf_\Omega|A|`, $`\eta_j\le[t^j](b_3\varepsilon(t)+b_3\mathrm e^t\sum_{r\ge1}(b_3t)^r\gamma^{2r}\bar\eta^{2r})`, and $`\zeta_j\le[t^j]b_4\mathrm e^t\eta(t)\gamma(t)/(2-\gamma(t))`, $`b_4=\mathrm e^{12/M}`. For $`b=\max(1,b_1,b_2,b_3,b_4)`, the unit-constant solution $`E_*,C_*,H_*,G_*` of $`E_*=1+b\mathrm e^tE_*(tC_*G_*+(btC_*^2G_*^2)^2/(1-btC_*^2G_*^2))`, $`C_*=1+b(\mathrm e^tE_*-1)`, $`H_*=1+b(E_*-1)+b\mathrm e^tbtC_*^2G_*^2/(1-btC_*^2G_*^2)` and $`G_*=1+b(\mathrm e^tH_*C_* /(2-C_*)-1)` is analytic near0, has nonnegative coefficients, and coefficientwise dominates these four normalized sequences. Thus each normalized coefficient is at most $`CB_0^j`.

*Parameters and scope.* All symbols refer to the exact actual normalized objects in the source; the statement specifies its fixed and varying parameters. Constants and thresholds precede all uniformly controlled parameters; allowed dependencies on a fixed marking count or fixed order are stated explicitly.

*Formalization boundary.* The four-row certificate represents the normalized coefficient suprema, proves the coefficientwise inequalities and supplies an analytic majorant with exponential coefficient bounds.
:::

:::proof "v5:claim:polynomial-coefficient-majorants" (uses := "v5:claim:kernel-moment-bounds, v5:lem:majorant")

Apply the exact finite coefficient rules to the child/moment/shift/count estimates. At each order use stage order profile,cusp,genus,descent. The displayed analytic system has a strictly lower triangular Jacobian after subtracting constant terms. Apply the analytic majorant lemma and Cauchy bounds. Do not assume the final coefficient-bounds lemma to establish the inequalities used to prove it.

:::

:::lemma_ "v5:lem:tails" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.topology_tails, WP.separatingSTail, WP.separatingTTail, WP.actual_topology_tails") (uses := "v5:eq:TL18")
%%%
source := { document := "paper-v5", spans := #[{ page := "125", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:tails", citation := "D.5 — Topological tails in a square-root marking range", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 802, endLine := 816 } }] }
%%%

*D.5 — Topological tails in a square-root marking range.*

Fix $`M_0>0`. There are $`C_{M_0},B_{M_0}` such that, for all sufficiently
large $`h` and all $`1\le p\le M_0\sqrt h`,
$$`\begin{aligned}
 S_{g,p}^{[L]}&\le C_{M_0}\left(\frac{B_{M_0}(p+L)}h\right)^L,
                  &&2\le L\le\sqrt h,\\
 T_{g,p}^{[L]}&\le C_{M_0}\left(\frac{B_{M_0}(p+L)}h\right)^L,
                  &&1\le L\le\sqrt h,
 \end{aligned}`
the second bound being used only for $`p\ge2`. The ranges of $`L` start at
the stability minima two and one respectively.

*Parameters and scope.* For every fixed M0>0 there are C\_M0,B\_M0 and a sufficiently large h threshold. All 1≤p≤M0 sqrt(h), Y∈\[0,y0\]; S losses2≤L≤sqrt(h), T losses1≤L≤sqrt(h) only for p≥2. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Both geometric tails have the same square-root cutoff and constants. The first starts at two, the second at one and requires at least two markings. The application fixes the intersection theory to the joint WP construction.
:::

:::proof "v5:lem:tails" (uses := "v5:eq:TL16, v5:eq:TL17, v5:ext:stirling, v5:lem:lower, v5:lem:upper")

Use harmonic comparison for a coarse all-zero logarithmic Gamma estimate. Stirling entropy controls macroscopic loss; exact cusp/genus inequalities and subset Gamma counts give a geometric small-loss series. Compare one-marking S to T\_g,2.

:::

:::lemma_ "v5:lem:first-order" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.growing_marking_first_order, WP.actual_growing_marking_first_order") (uses := "v5:def:formal-hierarchy")
%%%
source := { document := "paper-v5", spans := #[{ page := "126", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:first-order", citation := "D.6 — First-order true profile and scalar bounds", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 861, endLine := 869 } }] }
%%%

*D.6 — First-order true profile and scalar bounds.*

Fix $`M_0>0`. For all sufficiently large $`h`, all $`1\le p\le M_0\sqrt h`
and all degree tuples,
$$`0\le1-c_{g,p}(\mathbf d)
 \le\min\{1,C_{M_0}D(D+p+1)/h\},\qquad
 |\mathsf C_p(h)-1|+|\mathsf G_p(h)-1|\le C_{M_0}(p+1)/h.`

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* For every positive marking constant the threshold is uniform in the marking range up to that constant times the square root of complexity. The profile estimate retains its minimum with one. The application fixes the intersection theory to the joint WP construction.
:::

:::proof "v5:lem:first-order" (uses := "v5:eq:H9, v5:eq:TL12, v5:eq:TL14, v5:lem:tails")

Adjacent recursion subtraction and minimum-loss tails bound each profile increment; sum the path. Apply signed dilaton moments, KdV at degree one, and exact p=1 descent.

:::

:::definition "v5:def:polynomial-strata" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.thresholdPattern, WP.V5.Task2.HigherOrder.PolynomialOnThresholdStrata") (uses := "v5:def:formal-hierarchy")
%%%
source := { document := "paper-v5", spans := #[{ page := "126", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Finite threshold stratification of the degree lattice", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 889, endLine := 901 } }] }
%%%

*Finite threshold stratification of the degree lattice.*

For an integer $`b\ge0`, a threshold-b stratum in $`\mathbb N^p` prescribes each coordinate either as one of $`0,\ldots,b-1` or as belonging to $`[b,\infty)`. The latter coordinates are free. A function is polynomial on these strata if each restriction is a polynomial in the free coordinates. The hierarchy uses the path raising $`d_1` to its value, then $`d_2`, and so forth; its independence is proved later.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:def:polynomial-strata"

Definition of threshold strata and the fixed lexicographic coordinate path.

:::

:::lemma_ "v5:rev:lem:stratification" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.Repr.strictBoundaryThreshold, WP.V5.Task2.HigherOrder.Repr.strictThresholdPattern, WP.V5.Task2.HigherOrder.Repr.stratifiedAdjacentSource, WP.V5.Task2.HigherOrder.Repr.JointStratumPolynomial, WP.V5.Task2.HigherOrder.Repr.UsesOnlyFreeCoordinates, WP.V5.Task2.HigherOrder.Repr.strict_joint_stratification, WP.V5.Task2.HigherOrder.Repr.joint_strict_joint_stratification") (uses := "v5:def:polynomial-strata")
%%%
source := { document := "paper-v5", spans := #[{ page := "126", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem:stratification", citation := "D.7 — Polynomial stratification and finite kernel-data algorithm", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 903, endLine := 928 } }] }
%%%

*D.7 — Polynomial stratification and finite kernel-data algorithm.*

Define $`b_0=0` and $`b_K=2b_{K-1}+2K+4` for $`K\ge1`. For every $`K\ge0`
and $`p\ge1`:


-  the coefficient $`\mathbf d\mapsto e_{p,K}(\mathbf d)` is
polynomial on the strata of threshold $`b_K`, of total degree at most
$`2K` in the free coordinates;

-  for $`K\ge1` and each direction $`i`, the adjacent coefficient
$`\mathbf d\mapsto[t^K](\mathsf A_{p,i}+\mathsf N_{p,i}+\mathsf S_{p,i})(\mathbf d)`
is polynomial on the strata of threshold $`b_K`, of total degree at most
$`2K-1`;

-  the coefficients of the polynomials in (i) and
(ii), and the scalar coefficients $`\mathsf C_{p,K}`,
$`\mathsf G_{p,K}`, are finite combinations of the kernel moments
$`\sum_{\ell\ge\ell_0}w_\ell\ell^m` and $`\sum_{d\ge d_0}b_dd^m` with
$`\ell_0,d_0,m\le C(K,p)`, of finitely many $`w_\ell` and $`b_d`, of exact
amplitudes of complexity at most $`K`, of $`A`, and of scalar
coefficients of order less than $`K` (for the descent rule in
Equation D.18, also of the current-order scalar coefficients
$`\mathsf C_{1,K},\mathsf C_{3,K},\mathsf G_{2,K}`, which precede
$`\mathsf G_{1,K}` in the stage order).

In particular, for fixed $`p` and $`K` the rules
Equation D.15--Equation D.18 use finitely many kernel data, and
$`|e_{p,K}(\mathbf d)|\le C_{p,K}(D+1)^{2K}`.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The realized theory has the stated threshold strata. One finite data bound and the profile, adjacent, cusp and genus polynomials are chosen before the evaluation point and degrees. The two degree bounds, free coordinates and uniform growth estimate are retained.
:::

:::proof "v5:rev:lem:stratification" (uses := "v5:claim:kernel-moment-bounds, v5:def:formal-hierarchy")

Induct on order K. At threshold bK=2b\_(K−1)+2K+4, merger degrees and nonseparating pair ranges stabilize; split small dimensions exclude free coordinates from the bounded component. Faulhaber sums raise degree by at most one. Sum the chosen coordinate path, then evaluate scalar moment sums and descent in stage order.

:::

:::proposition "v5:claim:finite-product-remainders" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.HigherOrder.exact_product_remainder_identity, WP.HigherOrder.exact_inverse_defect_identity, WP.HigherOrder.exact_inverse_remainder_identity, WP.HigherOrder.exact_product_remainder_norm_le, WP.HigherOrder.exact_inverse_remainder_norm_le") (uses := "v5:def:formal-hierarchy")
%%%
source := { document := "paper-v5", spans := #[{ page := "128", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Finite product and inverse identities with a single remainder", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1074, endLine := 1099 } }] }
%%%

*Finite product and inverse identities with a single remainder.*

Let exact factors have finite expansions $`F_i=T_{<q}F_i^{\rm form}+R_{F_i}(q)`. Then $`\prod_iF_i-T_{<q}\prod_iF_i^{\rm form}=R_{F_1}(q)\prod_{i>1}F_i+\sum_{j<q}f_{1,j}h^{-j}(\prod_{i>1}F_i-T_{<q-j}\prod_{i>1}F_i^{\rm form})`. Iterating leaves exactly one remainder in each term, with known coefficients before it and exact factors after it. If $`d_j` are finite formal inverse coefficients, then $`\mathsf C T_{<q}(1/\mathsf C)-1=\sum_{j<q}d_jh^{-j}(\mathsf C-T_{<q-j}\mathsf C)`, so the inverse remainder is controlled by these finite products when the exact inverse is bounded.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:claim:finite-product-remainders"

Expand the first exact factor into its finite truncation and one remainder, recurse through the other factors, then multiply the truncated inverse to derive the inverse identity. This is a finite algebraic identity, with no convergence assumption.

:::

:::lemma_ "v5:claim:polynomial-remainder-majorant" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.Remaining.profileTrueRemainder, WP.V5.Task2.HigherOrder.Remaining.cuspTrueRemainder, WP.V5.Task2.HigherOrder.Remaining.genusTrueRemainder, WP.V5.Task2.HigherOrder.Remaining.rawRemainderSup, WP.V5.Task2.HigherOrder.Remaining.RepresentsRemainderSup, WP.V5.Task2.HigherOrder.Remaining.ExactFactorControl, WP.V5.Task2.HigherOrder.Remaining.knownCoefficientMajorant, WP.V5.Task2.HigherOrder.Remaining.knownAndExactMajorant, WP.V5.Task2.HigherOrder.Remaining.weightedLossTail, WP.V5.Task2.HigherOrder.Remaining.errorKernelE, WP.V5.Task2.HigherOrder.Remaining.errorKernelH, WP.V5.Task2.HigherOrder.Remaining.errorKernelG, WP.V5.Task2.HigherOrder.Remaining.errorForcing, WP.V5.Task2.HigherOrder.Remaining.totalErrorSeries, WP.V5.Task2.HigherOrder.Remaining.seriesLE, WP.V5.Task2.HigherOrder.Remaining.RemainderFourInequalities, WP.V5.Task2.HigherOrder.Remaining.scalarErrorMajorant, WP.V5.Task2.HigherOrder.Remaining.SeriesAnalyticNearZero, WP.V5.Task2.HigherOrder.Remaining.polynomial_remainder_four_majorants, WP.V5.Task2.HigherOrder.Remaining.actual_polynomial_remainder_four_majorants")
%%%
source := { document := "paper-v5", spans := #[{ page := "129", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Explicit linear majorant for the true polynomially weighted remainders", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1043, endLine := 1072 } }, { citation := "Source convention or proof step — Explicit linear majorant for the true polynomially weighted remainders", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1142, endLine := 1195 } }] }
%%%

*Explicit linear majorant for the true polynomially weighted remainders.*

For $`L\ge1` normalize the true profile, cusp and genus remainder suprema by $`S_L^{2L}h^{-L}`, using p≥2 for $`\mathscr H_L` and p=1 for $`\mathscr G_L`; invalid degree profiles are zero. Let $`F_0=C/(1-B_0t)` majorize normalized known coefficients, $`V=C_{\rm ex}+F_0`, and $`\mathscr R=\mathscr E+\mathscr C+\mathscr H+\mathscr G`. There are fixed b and $`\delta_0>0` such that coefficientwise $`\mathscr E\preceq F+K_E\mathscr R`, $`\mathscr C\preceq F+b\mathscr E`, $`\mathscr H\preceq F+b\mathscr E+K_H\mathscr R`, and $`\mathscr G\preceq F+b(\mathscr H+\mathscr C)+K_G\mathscr R`, where $`K_E=b\mathrm e^{bt}(tV^2+\sum_{r\ge2}(2r+1)(bt)^rV^{2r})`, $`K_H=b\mathrm e^{bt}\sum_{r\ge1}2r(bt)^rV^{2r}`, $`K_G=b(\mathrm e^{bt}V^3-V(0)^3)`, and $`F=bV^3\mathrm e^{bt}/(1-btV^2)^3+b/(1-\delta_0^{-1}t)`. The kernels have zero constant term. For a fixed $`A_0>0`, $`\mathscr R` is dominated by $`\mathscr R_*=A_0F/(1-A_0(K_E+K_H+K_G))`, analytic near0, hence $`\mathscr R_L\le CB^L`. The bounds include both the small-weight region $`S_L^2/h<\delta_0` and its complementary forcing region.

*Parameters and scope.* All symbols refer to the exact actual normalized objects in the source; the statement specifies its fixed and varying parameters. Constants and thresholds precede all uniformly controlled parameters; allowed dependencies on a fixed marking count or fixed order are stated explicitly.

*Formalization boundary.* The four remainder series represent the original errors. Their kernels have zero constant terms, and the scalar analytic majorant controls every coefficient. The verified second-profile result supplies the path independence argument.
:::

:::proof "v5:claim:polynomial-remainder-majorant" (uses := "v5:claim:finite-product-remainders, v5:claim:kernel-moment-bounds, v5:ext:cauchy-coefficient, v5:lem:coefficient-bounds, v5:lem:first-order, v5:lem:tails")

Use exact finite product/inverse identities with exactly one remainder, preserving shifts, count the possible remainder positions, and absorb topology/shift/cutoff forcing into the explicit F. Current-order dependencies follow the lower-triangular stage order; all kernel contributions otherwise involve smaller order. The L=1 base is the first-order estimate; Cauchy on the analytic scalar majorant closes induction.

:::

:::proposition "v5:eq:gevrey-envelope" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.W_all_marking_gamma_envelope, WP.actual_W_all_marking_gamma_envelope") (uses := "v5:eq:P9, v5:eq:TL9")
%%%
source := { document := "paper-v5", spans := #[{ page := "130", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:gevrey-envelope", citation := "D.35 — Uniform all-marking leading Gamma envelope", text := some { path := "source/arxiv-v5/appC1-gevrey-coefficients.tex", startLine := 56, endLine := 62 } }] }
%%%

*D.35 — Uniform all-marking leading Gamma envelope.*

There is a constant $`C>0` such that, simultaneously for every stable $`(g,p)` with $`p\ge1`, $`h=2g-2+p` and every $`Y\in[0,y_0]`,

$$`W_{g,p}(Y)\le C\,\Gamma(h)A(Y)^{-h}/\sqrt h.`

No restriction $`p\le\eta h`, truncation order, or growing-marking expansion is a premise of this envelope.

*Parameters and scope.* Choose C>0 before all stable g,p with p≥1 and all closed Y; h=2g−2+p≥1.

*Formalization boundary.* The gamma envelope holds for every stable positive marking count on the entire real interval, before imposing the smaller linear marking range. The application fixes the intersection theory to the joint WP construction.
:::

:::proof "v5:eq:gevrey-envelope" (uses := "v5:claim:genus-ratio-zero-one-markings, v5:claim:positive-recursion-determination, v5:eq:TL17, v5:prop:prefactor")

For fixed p=1,2, cancel the exact normalization powers in the independently proved leading prefactor and extend to closed Y and bounded stable genera by positivity/compactness. Repeated constant-one genus exchange reduces arbitrary even p to two and odd p to three. One separately proved p=1 bounded genus ratio finishes the odd case. This is proved before the stronger linear-order tail clauses.

:::

:::lemma_ "v5:lem:linear-tails" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.linear_marking_and_order_ranges, WP.actual_linear_marking_and_order_ranges")
%%%
source := { document := "paper-v5", spans := #[{ page := "130", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:linear-tails", citation := "D.8 — Linear marking and order ranges", text := some { path := "source/arxiv-v5/appC1-gevrey-coefficients.tex", startLine := 56, endLine := 77 } }] }
%%%

*D.8 — Linear marking and order ranges.*

There are constants $`\eta,c\in(0,1)` and $`C,B>0` with the following
properties, uniformly in $`Y\in[0,y_0]`. For every stable $`(g,p)` with
$`p\ge1` and $`h=2g-2+p`,
$$`W_{g,p}\le C\,\Gamma(h)A^{-h}/\sqrt h .`
If moreover $`p\le\eta h`, the bounds Equation D.30 hold, with the
constants $`C,B`, for all $`L\le ch` above the same stability minima
(the bound for $`T_{g,p}^{[L]}` when $`p\ge2`), and, for all degree
tuples $`\mathbf d` with $`D=|\mathbf d|`,
$$`|\mathsf C_p(h)-1|+|\mathsf G_p(h)-1|\le C(p+1)/h,
 \qquad
 0\le1-c_{g,p}(\mathbf d)
 \le\min\{1,CD(D+p+1)/h\}.`
The envelope Equation D.35 uses only
Proposition Result 7.1 at $`p\in\{1,2\}`, the exact
inequalities Equation 6.8--Equation 6.9 and Equation 6.19 at
$`p=1`; no expansion in a growing number of markings enters.
For clarity, the referenced tail bounds mean $$`S_{g,p}^{[L]}\le C[B(p+L)/h]^L\quad(2\le L\le ch),\qquad T_{g,p}^{[L]}\le C[B(p+L)/h]^L\quad(1\le L\le ch,\ p\ge2).`
The same one simultaneous choice of $`\eta,c,C,B` serves the envelope, tails, scalar and profile clauses.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The common constants cover the gamma envelope, both tails up to linear order, and the first-order bounds in the linear marking range. The two stability minima remain distinct. The application fixes the intersection theory to the joint WP construction.
:::

:::proof "v5:lem:linear-tails" (uses := "v5:claim:genus-ratio-zero-one-markings, v5:eq:TL16, v5:eq:TL17, v5:ext:stirling, v5:lem:tails, v5:prop:prefactor")

From the independently normalized p=1,2 leading prefactor and exact genus inequalities get a common all-marking Gamma upper envelope; exact cusp insertions give a lower envelope with exp(−Cp). Orient smaller components, sum low losses geometrically and use Stirling entropy for macroscopic losses with p≤eta h. Choose c after the entropy rate. Adjacent subtraction and exact dilaton/KdV give profile/scalar first-order bounds.

:::

:::proposition "v5:claim:gevrey-coefficients" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.recursive_gevrey_one_coefficients, WP.HigherOrder.V5.common_complex_gevrey_one_coefficients, WP.V5.Task2.HigherOrder.actual_recursive_gevrey_one_coefficients, WP.HigherOrder.V5.actual_common_complex_gevrey_one_coefficients") (uses := "v5:def:formal-hierarchy")
%%%
source := { document := "paper-v5", spans := #[{ page := "131", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Single-factorial formal recursive coefficient bounds", text := some { path := "source/arxiv-v5/appC1-gevrey-coefficients.tex", startLine := 154, endLine := 166 } }, { citation := "Source convention or proof step — Single-factorial formal recursive coefficient bounds", text := some { path := "source/arxiv-v5/appC1-gevrey-coefficients.tex", startLine := 186, endLine := 213 } }, { citation := "Source convention or proof step — Single-factorial formal recursive coefficient bounds", text := some { path := "source/arxiv-v5/appC1-gevrey-coefficients.tex", startLine := 353, endLine := 407 } }] }
%%%

*Single-factorial formal recursive coefficient bounds.*

For each fixed $`0<\sigma<\log\rho` there are $`C,B,M>0` and one complex neighborhood $`\Omega` of $`[0,y_0]` such that for every $`p\ge1`, $`j\ge0` and nonnegative degree tuple, $`\|e_{p,j}(\mathbf d)\|_\Omega\le CB^j(p+Mj)^j\mathrm e^{\sigma D}` and $`\|\mathsf C_{p,j}\|_\Omega+\|\mathsf G_{p,j}\|_\Omega\le CB^j(p+Mj)^j`. Constants are uniform in p,j,D. This subclaim concerns the formal coefficients, independently of the true remainder proof.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The coefficient bound holds for every positive exponent below the logarithmic radius. The complex extensions agree with all three real coefficient families on the full real interval. The application fixes the intersection theory to the joint WP construction.
:::

:::proof "v5:claim:gevrey-coefficients" (uses := "v5:lem:coefficient-bounds, v5:lem:majorant, v5:rev:lem:path-sum")

Apply the exponential path-sum estimate to the finite coefficient rules. Kernel functionals are bounded because sigma<log(rho). The explicit E,C,H,G majorant has a lower-triangular Jacobian, so normalized coefficients grow geometrically. Fix one a and absorb 1/a into M.

:::

:::proposition "v5:prop:gevrey-hierarchy" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.recursive_gevrey_one, WP.V5.Task2.HigherOrder.actual_recursive_gevrey_one") (uses := "v5:def:formal-hierarchy")
%%%
source := { document := "paper-v5", spans := #[{ page := "131", pdf := some { path := "source/paper-v5.pdf" }, anchor := "prop:gevrey-hierarchy", citation := "D.9 — Single-factorial recursive bounds", text := some { path := "source/arxiv-v5/appC1-gevrey-coefficients.tex", startLine := 154, endLine := 180 } }] }
%%%

*D.9 — Single-factorial recursive bounds.*

Let $`\rho>1` be as in Equation D.20, and fix
$`0<\sigma<\log\rho`. There are $`C,B,M>0` and a complex
neighborhood $`\Omega` of $`[0,y_0]` such that
$$`\begin{split}
 \|e_{p,j}(\mathbf d)\|_\Omega
    &\le CB^j(p+Mj)^j\mathrm{e}^{\sigma D},\\
 \|\mathsf C_{p,j}\|_\Omega+\|\mathsf G_{p,j}\|_\Omega
    &\le CB^j(p+Mj)^j.
 \end{split}`
For every stable state with $`p\ge1`, $`h\ge1`, and every $`L\ge1`,
uniformly for real $`Y\in[0,y_0]`,
$$`\begin{split}
 \left|c_{g,p}(\mathbf d)-\sum_{j<L}e_{p,j}(\mathbf d)h^{-j}\right|
    &\le CB^L(p+ML)^Lh^{-L}\mathrm{e}^{\sigma D},\\
 \left|\mathsf C_p(h)-\sum_{j<L}\mathsf C_{p,j}h^{-j}\right|
 +\left|\mathsf G_p(h)-\sum_{j<L}\mathsf G_{p,j}h^{-j}\right|
    &\le CB^L(p+ML)^Lh^{-L}.
 \end{split}`
Invalid-degree profiles and invalid genus numerators are zero, as in
Proposition Result D.3.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* One choice of domain and constants works for the coefficient and remainder targets at each admissible exponent. The estimate is simultaneous in the order and the degrees. The application fixes the intersection theory to the joint WP construction.
:::

:::proof "v5:prop:gevrey-hierarchy" (uses := "v5:claim:gevrey-coefficients, v5:claim:gevrey-remainders")

Combine the separately proved formal coefficient and actual remainder clauses. All p≥1 and all L≥1 are quantified, not only fixed p or L≤ch; a small-weight proof applies in a linear range and trivial large-weight bounds cover the rest.

:::

:::proposition "v5:claim:gevrey-remainders" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.recursive_gevrey_one_remainders, WP.V5.Task2.HigherOrder.actual_recursive_gevrey_one_remainders")
%%%
source := { document := "paper-v5", spans := #[{ page := "131", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — True recursive remainders in the exponential degree norm", text := some { path := "source/arxiv-v5/appC1-gevrey-coefficients.tex", startLine := 167, endLine := 179 } }, { citation := "Source convention or proof step — True recursive remainders in the exponential degree norm", text := some { path := "source/arxiv-v5/appC2-gevrey-remainders.tex", startLine := 23, endLine := 215 } }] }
%%%

*True recursive remainders in the exponential degree norm.*

For each fixed $`0<\sigma<\log\rho` there are $`C,B,M>0` such that for every stable $`(g,p)` with $`p\ge1,h=2g-2+p\ge1`, every integer $`L\ge1`, every nonnegative degree tuple and all real $`Y\in[0,y_0]`, $`|c_{g,p}(\mathbf d)-\sum_{j<L}e_{p,j}(\mathbf d)h^{-j}|\le CB^L(p+ML)^Lh^{-L}\mathrm e^{\sigma D}`, and the sum of the corresponding absolute remainders for $`\mathsf C_p(h)` and $`\mathsf G_p(h)` is at most $`CB^L(p+ML)^Lh^{-L}`. Invalid-degree profiles and invalid genus numerators are zero. For fixed p, $`(p+ML)^L\le C_p^LL!`; every exponentially summable degree functional therefore has a Gevrey-1 remainder as well.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The recursive estimate applies at all positive truncation orders and keeps the exponential degree factor on the profile only. The invalid-index conventions are retained. The application fixes the intersection theory to the joint WP construction.
:::

:::proof "v5:claim:gevrey-remainders" (uses := "v5:claim:finite-product-remainders, v5:claim:gevrey-coefficients, v5:eq:TL15, v5:eq:TL16, v5:eq:TL17, v5:eq:TL27, v5:lem:linear-tails, v5:rev:lem:path-sum")

Normalize by delta^L exp((varsigma1+a)D), delta=(p+ML/a)/h. Large weights use exact bounded quantities and formal bounds; large degree is exponentially suppressed. At small weights apply the one-remainder product identity, path-sum estimate at the adapted exponent, linear topology tails, and shifts controlled by r/h and L/h rather than L²/h. A nilpotent stage matrix plus zero-constant kernel gives an analytic error majorant.

:::

:::lemma_ "v5:rev:lem:path-sum" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.Remaining2.pathWeight, WP.V5.Task2.HigherOrder.Remaining2.rawPathCoefficientSup, WP.V5.Task2.HigherOrder.Remaining2.LinearAllocation, WP.V5.Task2.HigherOrder.Remaining2.scalarOrder, WP.V5.Task2.HigherOrder.Remaining2.shiftedScalarOrder, WP.V5.Task2.HigherOrder.Remaining2.scalarSupProduct, WP.V5.Task2.HigherOrder.Remaining2.linearShiftCoefficient, WP.V5.Task2.HigherOrder.Remaining2.mergerChildSummand, WP.V5.Task2.HigherOrder.Remaining2.mergerChildSum, WP.V5.Task2.HigherOrder.Remaining2.nonseparatingChildSummand, WP.V5.Task2.HigherOrder.Remaining2.nonseparatingChildSum, WP.V5.Task2.HigherOrder.Remaining2.allocatedLinearTerm, WP.V5.Task2.HigherOrder.Remaining2.IsDegreePath, WP.V5.Task2.HigherOrder.Remaining2.allocatedPathNorm, WP.V5.Task2.HigherOrder.Remaining2.fullLinearCoefficient, WP.V5.Task2.HigherOrder.Remaining2.completeComplexJet, WP.V5.Task2.HigherOrder.Remaining2.fullLinearPathNorm, WP.V5.Task2.HigherOrder.Remaining2.fullScalarBudget, WP.V5.Task2.HigherOrder.Remaining2.fullLinearBudget, WP.V5.Task2.HigherOrder.Remaining2.boundedNodeDegrees, WP.V5.Task2.HigherOrder.Remaining2.exponential_degree_path_sum, WP.V5.Task2.HigherOrder.Remaining2.joint_exponential_degree_path_sum") (uses := "v5:def:formal-hierarchy")
%%%
source := { document := "paper-v5", spans := #[{ page := "132", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem:path-sum", citation := "D.10 — Path-sum estimate in exponential degree norms", text := some { path := "source/arxiv-v5/appC1-gevrey-coefficients.tex", startLine := 215, endLine := 277 } }] }
%%%

*D.10 — Path-sum estimate in exponential degree norms.*

Fix $`0<\sigma_0<\sigma_1<\log\rho`, $`M\ge\max(2,2(\sigma_1-\sigma_0))`, $`0<a\le\sigma_1-\sigma_0`, and set $`Z_j=p+Mj/a`. Profiles at order j are measured against $`Z_j^j\mathrm e^{(\sigma_0+a)D}` and scalars against $`Z_j^j`. Let $`j\ge1`, let $`C_0,\rho` be as in Equation D.20, and let $`C`,
$`C_1` denote constants depending only on $`\sigma_0,\sigma_1,\rho,C_0`
and $`\sup_\Omega|A|`.


- (Linear terms.) Consider a term of
$`[t^j](\mathsf A_{p,i}+\mathsf N_{p,i})` in Equation D.15 whose child
profile coefficient has order $`k`, whose scalar coefficients have total
order $`i` (one cusp coefficient in $`\mathsf A`; one cusp and one genus
coefficient in $`\mathsf N`) and whose shift has degree $`q`, so that
$`i+k+q=j-1`. Bound the child profile coefficient in the norm with
exponent $`a'=ak/j`, so that $`Mk/a'=Mj/a` (for $`k=0` the child profile
is the constant one and no norm is needed), and write $`\Gamma_i` for the
product of the normalized scalar suprema involved ($`\gamma_i`, or
$`\gamma_{i_1}\bar\eta_{i_2}` with $`i_1+i_2=i`). At a parent state with
$`p` markings and degree sum $`m` the term is bounded by
$$`C(2m+p+1)\;\varepsilon_kZ_j^{\,k}\mathrm{e}^{a/M}\cdot
 \Gamma_iZ_j^{\,i}\cdot\frac{(a/M)^qZ_j^{\,q}}{q!}\;
 \mathrm{e}^{(\sigma_0+a')m}.`
Summing Equation D.39 along a coordinate path from
$`\mathbf0` to $`\mathbf d`, with $`D=|\mathbf d|`, gives at most
$$`C(D+p+1)\,\mathrm{e}^{(\sigma_0+a')D}\;
 \varepsilon_k\Gamma_i\,\mathrm{e}^{a/M}\frac{(a/M)^q}{q!}\,Z_j^{\,j-1}.`
Division by the parent normalization
$`Z_j^{\,j}\mathrm{e}^{(\sigma_0+a)D}` leaves the factor
$`Z_j^{-1}(D+p+1)\mathrm{e}^{-(a-a')D}`, and, since $`a-a'=a(j-k)/j`,
$$`\sup_{D\ge0}\,(D+p+1)\,\mathrm{e}^{-a(j-k)D/j}
 \le p+1+\frac{j}{\mathrm{e}\,a(j-k)}\le3Z_j .`
Hence the normalized contribution of all linear terms of order $`j` is at
most
$$`C\mathrm{e}^{a/M}\sum_{i+k+q=j-1}\varepsilon_k\,\Gamma_i\,\frac{(a/M)^q}{q!},`
the power count being $`1+i+k+q=j`.

- (Separating terms.) In a term of Equation D.16 of loss
$`r=2u+s\ge2`, the bounded component has complexity $`r-1` and dimension
$$`3u+s-2=u+r-2\le\tfrac32r-2,`
so its node degree takes at most $`2r+1` values, independently of $`D` and
$`\ell`. Its amplitude, the label subsets and the node choice contribute
at most
$$`C^r\binom{p-1}s(2r+1)\Gamma(r-1)\le C_1^{\,r}(p+r)^r\le C_1^{\,r}Z_j^{\,r}.`
The degree path contributes the geometric sum
$`\sum_{m<D}\mathrm{e}^{(\sigma_0+a)m}\le C\mathrm{e}^{(\sigma_0+a)D}`, with
no factor $`D`, so the large child may be bounded at the parent exponent
$`a`. A shift of degree $`q` whose total denominator exponent is at most
$`r+i+k`, each shift being at most $`r`, costs at most
$$`\frac{(jr)^q}{q!}\le\Bigl(\frac aM\Bigr)^{q}Z_j^{\,q}\,\mathrm{e}^{r}.`
Every scalar factor of order $`v` in such a term has marking count at
most $`p+r` and $`r+v\le j`, hence weight at most $`Z_j^{\,v}`.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The common constants control every merger and nonseparating allocation in the actual complex jet. The complete path sum uses all coordinate paths and the stated degree weight. The separating term retains the stable dimension restriction, gamma factor, binomial count and rational shift coefficient bound.
:::

:::proof "v5:rev:lem:path-sum" (uses := "v5:claim:kernel-moment-bounds, v5:def:amplitude-state")

Measure a positive-order child k<j at smaller a′=ak/j, keeping its weight at most Z\_j+1. The exponential gap absorbs (D+p+1), costing one power Z\_j. For separating loss r use bounded-component dimension≤3r/2−2 to bound its node degree independently of D; the degree path is geometric and the rational shift is bounded by (a/M)^q Z\_j^q exp(r)/q!.

:::

:::proposition "v5:claim:endpoint-vanishing" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.endpoint_transport_vanishing, WP.V5.Task2.HigherOrder.actual_endpoint_transport_vanishing")
%%%
source := { document := "paper-v5", spans := #[{ page := "137", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Higher inverse-cusp coefficients vanish and divide analytically", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1241, endLine := 1270 } }] }
%%%

*Higher inverse-cusp coefficients vanish and divide analytically.*

Write the finite inverse-cusp expansion $`1/\mathsf C_p(h)=1+\beta_p/h+\sum_{j=1}^K\gamma_{p,j}h^{-j-1}+O_{p,K}(h^{-K-2})`, with $`\gamma_{p,1}=\gamma_p`. For every fixed $`p\ge1,j\ge1`, $`\gamma_{p,j}(y_0)=0` and $`\gamma_{p,j}/(Ar)` is analytic at $`y_0`. Division is bounded on one fixed smaller complex neighborhood, with no successive shrinkage as the order grows. The argument uses the actual endpoint remainder and the exact identity $`1/\mathsf C_p(h;y_0)=1-p/(5h)`; analyticity comes from the finite coefficient rules.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Every positive transport order vanishes at the critical point. The analytic quotients on nested neighborhoods have a common norm bound, giving the required uniform division.
:::

:::proof "v5:claim:endpoint-vanishing" (uses := "v5:claim:finite-product-remainders, v5:claim:gevrey-remainders, v5:claim:transport-correction, v5:ext:cauchy-coefficient")

Finite inverse identity transfers the true Gevrey remainder to 1/Cp at y0. Compare with the exact endpoint identity 1/Cp=1−p/(5h), then use uniqueness of asymptotic coefficients. Holomorphic coefficients vanish at y0, so division by the simple zero Ar is bounded on one fixed smaller neighborhood.

:::

:::proposition "v5:claim:painleve-jump-gevrey" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.HigherOrder.normalizedPainleveJump_gevrey, WP.HigherOrder.normalizedPainleveJump, WP.HigherOrder.jumpCoefficient_one, WP.HigherOrder.V5.actual_painleve_jump_gevrey")
%%%
source := { document := "paper-v5", spans := #[{ page := "138", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Gevrey remainder for the normalized adjacent Painlevé jump", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1272, endLine := 1333 } }] }
%%%

*Gevrey remainder for the normalized adjacent Painlevé jump.*

Use $`-u^{\prime\prime}/6+u^2=Z`, $`\mathfrak a=8\sqrt3/5`, $`\xi=\mathfrak a Z^{5/4}` and $`S_1=-i3^{1/4}/(2\sqrt\pi)`. For the adjacent tritronquée solutions define $`\mathfrak J(\xi)=(u_1(Z)-u_0(Z))/(-S_1\mathrm e^{-\xi}Z^{-1/8})`. There are $`C,B,\xi_0>0` such that for every integer $`L\ge1` and every real $`\xi\ge\xi_0`, $`|\mathfrak J(\xi)-\sum_{j<L}v_j\xi^{-j}|\le CB^LL!\xi^{-L}`, with $`v_0=1`, $`v_j=\mathfrak a^ju_{j,1}`. The first coefficient is $`v_1=-1/8`.

*Parameters and scope.* Painleve normalization −u″/6+u²=Z; a=8sqrt3/5, ξ=a Z^(5/4), S1=−i3^(1/4)/(2sqrt(pi)). There exist C,B,ξ0 such that all integers L≥1 and real ξ≥ξ0 satisfy the displayed jump bound. Constants do not depend on L. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:claim:painleve-jump-gevrey" (uses := "v5:ext:cauchy-coefficient, v5:ext:painleve-borel, v5:ext:painleve-leading")

Identify the two adjacent tritronquee solutions as lateral Borel sums using their vanishing constants on ±i infinity. Deform only finite initial Laplace-ray pieces around the first Borel singularity. Cauchy on the analytic singular factor and weighted L1 bounds on untouched tails produce CB^L L! ξ^-L uniformly in L; normalize by Kapaev S1, leaving CCH S symbolic.

:::

:::proposition "v5:claim:painleve-coefficient-gevrey" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.painleve_coefficient_complete, WP.HigherOrder.V5.actual_painleve_coefficient_gevrey")
%%%
source := { document := "paper-v5", spans := #[{ page := "139", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Uniform falling-factorial Painlevé coefficient expansion", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1362, endLine := 1406 } }] }
%%%

*Uniform falling-factorial Painlevé coefficient expansion.*

Let $`\nu_g=2g-1/2` and $`Z_g=(\pi i/S_1)\mathfrak a^{\nu_g}u_{g,0}/\Gamma(\nu_g)`. For one fixed sufficiently large $`\xi_0`, $`Z_g=\Gamma(\nu_g)^{-1}\int_{\xi_0}^{\infty}\mathrm e^{-\xi}\xi^{\nu_g-1}\mathfrak J(\xi)\,d\xi+O(D_1^g/\Gamma(\nu_g))`. There exist $`c_0,C,B>0` such that for all $`g\ge2` and integers $`0\le K\le c_0g`, $`|Z_g-\sum_{j=0}^K v_j\Gamma(\nu_g-j)/\Gamma(\nu_g)|\le CB^{K+1}(K+1)!g^{-K-1}`. Re-expansion and truncation in powers of $`g^{-1}` preserves this error bound.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected. Complete original source proof: Entire original coefficient Gevrey bounds with the unchanged independent GIKM/Painleve input. No new classical input or desired-result premise is added.
:::

:::proof "v5:claim:painleve-coefficient-gevrey" (uses := "v5:claim:painleve-jump-gevrey, v5:ext:cauchy-coefficient, v5:ext:painleve-contour, v5:ext:stirling")

Use the exact five-ray contour reduced to a single positive ray with a fixed-radius inner error. Substitute ξ=a t^(5/2), obtaining the normalized Gamma-weighted jump integral. Integrate the uniform jump remainder for K+1≤g/2, bound missing low integrals by exp(−c g log g), then re-expand finite Gamma ratios by a Cauchy radius proportional to1/(K+1).

:::

:::proposition "v5:claim:endpoint-leading-normalization" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.endpoint_leading_normalization, WP.V5.Task2.HigherOrder.actual_endpoint_leading_normalization") (uses := "v5:eq:H4")
%%%
source := { document := "paper-v5", spans := #[{ page := "139", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Independent IZ-to-WP leading endpoint normalization", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1408, endLine := 1416 } }, { citation := "Source convention or proof step — Independent IZ-to-WP leading endpoint normalization", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1526, endLine := 1544 } }] }
%%%

*Independent IZ-to-WP leading endpoint normalization.*

For $`g\ge2`, the Itzykson–Zuber identity gives $`\phi_g=-2^g u_{g,0}` and the explicit conversion $`\pi C_g(2^{3g-3})=Z_g\Xi(g)` of the source. Stirling cancellation gives $`\Xi(g)=1+O(g^{-1})`; the classical leading Painlevé input gives $`Z_g=1+O(g^{-1})`. Consequently $`\pi C_g(2^{3g-3})=1+O(g^{-1})`. This claim includes only this leading normalization and its algebraic conversion, not the all-order endpoint Gevrey theorem. Here $`\nu_g=2g-1/2`, $`\mathfrak a=8\sqrt3/5` and $`\Xi(g)=\frac{3^{1/4}}{2\sqrt\pi}\frac{4^g15^{3g-3}2^{2g}\Gamma(3g-2)\Gamma(\nu_g)}{3^{5g-5}\Gamma(5g-5)(5g-5)(5g-3)\mathfrak a^{\nu_g}}`.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The coefficient identity fixes the sign and the power of two. The normalized pure intersection factors as the normalized zero instanton times the gamma ratio and both factors approach one with inverse-genus error.
:::

:::proof "v5:claim:endpoint-leading-normalization" (uses := "v5:ext:iz, v5:ext:painleve-leading, v5:ext:stirling")

Insert IZ6.10, scale phi to u, normalize u by the classical Stokes amplitude, and compute the explicit Gamma product Xi. Stirling cancels the exponential and g powers, leaving exactly one. No recursive hierarchy, endpoint Gevrey remainder or full marked expansion is used.

:::

:::lemma_ "v5:claim:fixed-order-endpoint-expansion" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.fixed_order_endpoint, WP.V5.Task2.HigherOrder.actual_fixed_order_endpoint") (uses := "v5:eq:FE14")
%%%
source := { document := "paper-v5", spans := #[{ page := "139", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Independent endpoint asymptotics at each fixed truncation order", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1417, endLine := 1447 } }, { citation := "Source convention or proof step — Independent endpoint asymptotics at each fixed truncation order", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1453, endLine := 1483 } }, { citation := "Source convention or proof step — Independent endpoint asymptotics at each fixed truncation order", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1499, endLine := 1557 } }] }
%%%

*Independent endpoint asymptotics at each fixed truncation order.*

For every fixed integer $`K\ge0`, there exist constants depending on K such that $`\pi C_g(2^{3g-3})=1+\sum_{j=1}^Kd_jg^{-j}+O_K(g^{-K-1})` as $`g\to\infty`. For every fixed $`p\ge0,K\ge0`, with $`h=2g-2+p`, the exact normalized endpoint has $`\log E_{g,p}=\sum_{j=1}^K a^*_{p,j}h^{-j}+O_{p,K}(h^{-K-1})` and $`E_{g,p}=\sum_{j=0}^K\mathcal E_{p,j}h^{-j}+O_{p,K}(h^{-K-1})`, where $`\mathcal E_{p,0}=1` and $`\mathcal E_{p,j}=[t^j]\exp(\sum_{i=1}^ja^*_{p,i}t^i)`. The coefficients are exactly the finite re-expansions of FE14 and the GIKM fixed-order series, using the original IZ conversion. No constants uniform over K, no Gevrey norm, and no growing-order truncation are asserted.

*Parameters and scope.* All symbols refer to the exact actual normalized objects in the source; the statement specifies its fixed and varying parameters. Constants and thresholds precede all uniformly controlled parameters; allowed dependencies on a fixed marking count or fixed order are stated explicitly.

*Formalization boundary.* The order is fixed before the threshold. The pure intersection expansion and both the endpoint and logarithmic expansions have the next-order remainder in the original genus or complexity variable.
:::

:::proof "v5:claim:fixed-order-endpoint-expansion" (uses := "v5:claim:endpoint-leading-normalization, v5:ext:iz, v5:ext:painleve-fixed-order, v5:ext:stirling-fixed-order")

Use the independently verified classical fixed-order Painleve asymptotics. IZ and the explicit Gamma conversion identify pure-psi Cg; exact FE14 adds the finite p insertion product. At fixed order, ordinary Stirling/Gamma and finite analytic log/exponential re-expansions give the stated errors. This is also a logical fixed-K consequence of endpoint-gevrey, but the proof path should use only these independent classical inputs and exact conversions, not the stronger result.

:::

:::proposition "v5:eq:FE14" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.HigherOrder.exactEndpoint_formula, WP.HigherOrder.exactEndpoint, WP.HigherOrder.endpointInsertionFactor, WP.V5.Task2.HigherOrder.exact_endpoint_limit, WP.V5.Task2.HigherOrder.actual_exact_endpoint_limit") (uses := "v5:eq:H4")
%%%
source := { document := "paper-v5", spans := #[{ page := "140", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:FE14", citation := "D.49 — Exact normalized endpoint insertion identity", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1425, endLine := 1447 } }] }
%%%

*D.49 — Exact normalized endpoint insertion identity.*

For every $`g\ge2,p\ge0`, set $`h_0=2g-2`, $`h=h_0+p`, $`a_*=2/15` and $`E_{g,p}=\pi\overline U_{g,p}(0^p;y_0)/(\Gamma(h)4^{-g}a_*^{-h}\sqrt{a_*/(\pi h)})`. Then exactly $`E_{g,p}=Z_g\Gamma(h_0+3/2)R_p(h_0)/(\Gamma(h_0)h_0^{3/2}(1+4/(5h_0)))`, where $`R_p(h_0)=\sqrt{1+p/h_0}\prod_{i=0}^{p-1}(1+4i/(5h_0))/(1+i/h_0)`. The empty product is1. For $`p\ge1`, $`E_{g,p}` is the limit of $`\pi\Phi_g^{(p)}/\mathcal J_{g,p}` at the critical endpoint; at $`p=0` the same exact pure-psi expression defines it.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* The exact endpoint formula uses the zero-instanton normalization and the finite insertion product for all p, including its empty product. The one-sided marked ratio limit applies for p positive.
:::

:::proof "v5:eq:FE14" (uses := "v5:eq:PF12, v5:ext:iz")

String/dilaton gives the exact E\_(p+1)/E\_p ratio; the IZ base conversion fixes E\_g,0. Multiply the finite p insertion factors without asymptotic approximation.

:::

:::lemma_ "v5:rev:lem:endpoint-gevrey" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.endpoint_gevrey, WP.V5.Task2.HigherOrder.actual_endpoint_gevrey") (uses := "v5:eq:FE14")
%%%
source := { document := "paper-v5", spans := #[{ page := "140", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem:endpoint-gevrey", citation := "D.11 — Gevrey-1 endpoint expansion", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1453, endLine := 1483 } }] }
%%%

*D.11 — Gevrey-1 endpoint expansion.*

Use the original Painlevé normalization, $`\mathfrak a=8\sqrt3/5`, $`S_1=-i3^{1/4}/(2\sqrt\pi)`, $`\nu_g=2g-1/2`, and $`Z_g=(\pi i/S_1)\mathfrak a^{\nu_g}u_{g,0}/\Gamma(\nu_g)`. The exact endpoint $`E_{g,p}` is defined by FE14. Let $`h_0=2g-2` and $`h=h_0+p`. There are constants $`c_0,C,B>0` and, for
each $`p\ge0`, constants $`C_p,B_p>0` such that the following hold for all
$`g\ge2` and $`0\le K\le c_0g`.


-  With $`v_0=1` and $`v_j=\mathfrak a^ju_{j,1}`,
$$`\Bigl|Z_g-\sum_{j=0}^{K}v_j\frac{\Gamma(\nu_g-j)}{\Gamma(\nu_g)}\Bigr|
 \le CB^{K+1}(K+1)!\,g^{-K-1},`
and the same bound holds after re-expanding the sum in powers of
$`g^{-1}` or of $`h_0^{-1}` and truncating at order $`K`.
For each fixed $`p`, re-expansion in powers of $`h^{-1}` has remainder
at most $`C_pB_p^{K+1}(K+1)!h^{-K-1}`.

-  The function $`\log E_{g,p}` has an asymptotic expansion
$`\sum_{j\ge1}a^*_{p,j}h^{-j}` as $`g\to\infty`, whose coefficients are
obtained by re-expanding Equation D.49 and (i) in powers of
$`h^{-1}`, and
$$`\Bigl|\log E_{g,p}-\sum_{j=1}^Ka^*_{p,j}h^{-j}\Bigr|
 +\Bigl|E_{g,p}-\sum_{j=0}^K\mathcal E_{p,j}h^{-j}\Bigr|
 \le C_pB_p^{K+1}(K+1)!\,h^{-K-1},`
where $`\mathcal E_{p,j}=[t^j]\exp\bigl(\sum_{i=1}^ja^*_{p,i}t^i\bigr)`.

-  For the coefficients $`d_j` of Equation D.48, with $`d_0=1`,
$$`\Bigl|\pi C_g(2^{3g-3})-\sum_{j=0}^Kd_jg^{-j}\Bigr|
 \le CB^{K+1}(K+1)!\,g^{-K-1}.`

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* A common linear cutoff covers the gamma ratios, ordinary and shifted instanton series and pure intersection estimate. For each fixed marking count the logarithmic and exponential endpoint remainders have the prescribed single factorial.
:::

:::proof "v5:rev:lem:endpoint-gevrey" (uses := "v5:claim:endpoint-leading-normalization, v5:claim:log-gamma-shift-integral, v5:claim:painleve-coefficient-gevrey, v5:eq:FE14, v5:ext:cauchy-coefficient, v5:ext:log-gamma-binet, v5:ext:stirling")

Part(i) is the contour-integral factorial estimate and rational re-expansion. For(ii), take log of exact FE14, apply Binet/log-Gamma integral remainder and finite analytic insertion factors, then finite polynomial Cauchy estimates for logs/exponentials. For(iii), use independent leading normalization plus the explicit Xi Gamma product and its Binet remainder. No recursive-hierarchy result is used.

:::

:::proposition "v5:claim:log-gamma-shift-integral" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.External.log_gamma_ratio_laplace, WP.External.gammaLogRatioKernel, WP.HigherOrder.V5.actual_gamma_shift_integral")
%%%
source := { document := "paper-v5", spans := #[{ page := "141", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Exact normalized Gamma-shift Laplace integral", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1505, endLine := 1514 } }] }
%%%

*Exact normalized Gamma-shift Laplace integral.*

For every positive real $`h_0` and positive real $`\alpha`, the normalized Gamma ratio satisfies the exact identity

$$`\log\frac{\Gamma(h_0+\alpha)}{\Gamma(h_0)h_0^\alpha}=\int_0^\infty e^{-h_0t}\left[\alpha-\frac{1-e^{-\alpha t}}{1-e^{-t}}\right]\frac{dt}{t}.`

The source uses a fixed shift (in particular $`\alpha=3/2`) with $`h_0=2g-2>0`. This node records the exact integral. The endpoint theorem separately proves the kernel estimates and the resulting uniform-in-order remainder.

*Parameters and scope.* h0>0 and alpha>0 are real; t>0 is the integration variable. The geometric application has integer g≥2 and h0=2g−2.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:claim:log-gamma-shift-integral" (uses := "v5:ext:log-gamma-binet")

Integrate the exact digamma representation in the shift variable from 0 to alpha, subtract alpha log h0, and combine it with the elementary Laplace representation of log((h0+u)/h0). Fubini and the fundamental theorem give the displayed combined kernel. At zero the bracket is O\_alpha(t), while exponential decay controls infinity, so these operations require ordinary absolute-integrability checks rather than an assumed asymptotic theorem.

:::

:::proposition "v5:eq:FE11" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.HigherOrder.markedCoefficient_one_eq_firstMarkedCorrection, WP.HigherOrder.markedCoefficient, WP.HigherOrder.logarithmicMarkedCoefficient, WP.V5.Task2.HigherOrder.marked_coefficients_gevrey_one, WP.HigherOrder.V5.markedCoefficient_common_complex_gevrey_one, WP.HigherOrder.actual_markedCoefficient_one_eq_firstMarkedCorrection, WP.V5.Task2.HigherOrder.actual_marked_coefficients_gevrey_one, WP.HigherOrder.V5.actual_markedCoefficient_common_complex_gevrey_one") (uses := "v5:def:finite-marked-correction-coefficients")
%%%
source := { document := "paper-v5", spans := #[{ page := "142", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:FE11", citation := "D.50 — Gevrey bounds for marked correction coefficients", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1596, endLine := 1609 } }] }
%%%

*D.50 — Gevrey bounds for marked correction coefficients.*

For fixed $`p\ge1` and each $`j\ge1`, define $`a_{p,j}(Y)=a^*_{p,j}-\int_Y^{y_0}\gamma_{p,j}(v)/(A(v)r(v))\,dv` and $`\mathcal L_{p,j}(Y)=[t^j]\exp(\sum_{i=1}^ja_{p,i}(Y)t^i)`, with $`\mathcal L_{p,0}=1`. The independent endpoint coefficients are those of $`\log E_{g,p}`. The removable integrands give one common complex neighborhood with $`\|a_{p,j}\|+\|\mathcal L_{p,j}\|\le C_p\mathfrak B_p^jj!`, and $`\mathcal L_{p,1}=\mathcal L_p`.

*Parameters and scope.* All paper objects use their original normalization. A stable marked pair has g,p in N, p≥1 and h=2g−2+p≥1; D is the sum of nonnegative degrees. The real deformation parameter lies in \[0,y0\] unless the statement specifies the half-open interval. Every fixed-p constant may depend on p, never on genus, cusp count, degree or allowed truncation order; all further dependencies and restrictions are retained in the full statement. The full displayed quantifiers and endpoint conventions in statementVerso/statementTex are authoritative; no stronger uniformity is inferred from a fixed-order clause.

*Formalization boundary.* Both the logarithmic and exponential families extend to one complex neighborhood, with the same factorial estimate for every order. At order one the marked coefficient is the first correction. The application fixes the intersection theory to the joint WP construction.
:::

:::proof "v5:eq:FE11" (uses := "v5:claim:endpoint-vanishing, v5:claim:gevrey-coefficients, v5:rev:lem:endpoint-gevrey")

Define ap,j as the independent endpoint constant minus the convergent removable transport integral, and Lp,j by finite-order exponentiation. Single-factorial common-domain norms follow from coefficient bounds and bounded division/integration.

:::

:::lemma_ "v5:claim:fixed-order-marked-expansion" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.HigherOrder.fixed_order_marked, WP.V5.Task2.HigherOrder.actual_fixed_order_marked") (uses := "v5:def:finite-marked-correction-coefficients, v5:eq:PF3")
%%%
source := { document := "paper-v5", spans := #[{ citation := "Source convention or proof step — Uniform marked expansion at each fixed finite order", text := some { path := "source/arxiv-v5/08-higher-order.tex", startLine := 88, endLine := 104 } }, { citation := "Source convention or proof step — Uniform marked expansion at each fixed finite order", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1611, endLine := 1669 } }] }
%%%

*Uniform marked expansion at each fixed finite order.*

For every fixed $`p\ge1` and fixed integer $`K\ge0`, there exist $`C_{p,K},h_{p,K}>0` such that for all natural g with $`h=2g-2+p\ge h_{p,K}`, uniformly for $`0\le Y<y_0`, $`|\pi\Phi_g^{(p)}(X(Y))/\mathcal J_{g,p}(Y)-\sum_{j=0}^K\mathcal L_{p,j}(Y)h^{-j}|\le C_{p,K}h^{-K-1}`, and $`|\log(\pi\Phi_g^{(p)}(X(Y))/\mathcal J_{g,p}(Y))-\sum_{j=1}^K a_{p,j}(Y)h^{-j}|\le C_{p,K}h^{-K-1}`. For each fixed finite K the coefficients through that order extend holomorphically to a complex neighborhood of $`[0,y_0]` and are bounded there, with the neighborhood and bounds allowed to depend on p,K. The coefficients are exactly the original finite rules/integrals, not a newly chosen family. This component asserts no one-factorial bound, no order-proportional truncation and no exponentially small error in h.

*Parameters and scope.* All symbols refer to the exact actual normalized objects in the source; the statement specifies its fixed and varying parameters. Constants and thresholds precede all uniformly controlled parameters; allowed dependencies on a fixed marking count or fixed order are stated explicitly.

*Formalization boundary.* The fixed-order statement bounds both the normalized marked function and its logarithm, with common coefficient extensions on a complex neighborhood. The source uses the theorem statement and the proof in Appendix D.
:::

:::proof "v5:claim:fixed-order-marked-expansion" (uses := "v5:claim:finite-product-remainders, v5:claim:fixed-order-endpoint-expansion, v5:claim:transport-correction, v5:eq:PF11, v5:eq:PF15, v5:eq:PF16, v5:eq:TL12, v5:ext:cauchy-coefficient, v5:prop:hierarchy")

Finite-order version of the source transport proof: use the polynomial true hierarchy at finitely many orders and fixed p, which gives O\_p,N(h^-N) scalar remainders. At the endpoint compare the finite inverse expansion with exact1/Cp=1−p/(5h) to get vanishing of each finitely many gamma coefficients; polynomial-hierarchy holomorphy supplies the removable quotients. Match the independently computed fixed-order endpoint value at distance h^-K-2 using PF15/PF16. Retain two extra fixed derivative orders so the accumulated endpoint logarithm is absorbed into O\_p,K(h^-K-1), then exponentiate. This is a proposed source-faithful weak component and finite-order adaptation of the written proof, not a completed new Lean proof. The existing old G2 theorem independently supports this component after a wrapper/review.

:::

:::definition "v5:def:finite-marked-correction-coefficients" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.HigherOrder.transportCoefficient, WP.HigherOrder.endpointLogCoefficient, WP.HigherOrder.logarithmicMarkedCoefficient, WP.HigherOrder.markedCoefficient, WP.HigherOrder.finiteLog, WP.HigherOrder.finiteExp") (uses := "v5:def:formal-hierarchy, v5:eq:FE14, v5:ext:painleve-fixed-order")
%%%
source := { document := "paper-v5", spans := #[{ citation := "Source convention or proof step — Pure finite coefficient rules for marked transport, without growing-order norm claims", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1241, endLine := 1247 } }, { citation := "Source convention or proof step — Pure finite coefficient rules for marked transport, without growing-order norm claims", text := some { path := "source/arxiv-v5/appC-marked-expansion.tex", startLine := 1596, endLine := 1602 } }] }
%%%

*Pure finite coefficient rules for marked transport, without growing-order norm claims.*

For fixed $`p\ge1` and a finite requested order K, define the coefficients $`\gamma_{p,j}` through order K by formal inversion $`1/\mathsf C_p(h)=1+\beta_p/h+\sum_{j\ge1}\gamma_{p,j}h^{-j-1}` of the finite hierarchy. Let $`a^*_{p,j}` be the coefficients obtained by finite formal logarithm and re-expansion of the exact endpoint identity FE14 with the fixed-order GIKM series. Define $`a_{p,j}(Y)=a^*_{p,j}-\int_Y^{y_0}\gamma_{p,j}(v)/(A(v)r(v))\,dv` and $`\mathcal L_{p,j}(Y)=[t^j]\exp(\sum_{i=1}^ja_{p,i}(Y)t^i)` through j=K, with $`\mathcal L_{p,0}=1`. These are the identical finite coefficients used in FE11; the definition asserts no uniform-in-order coefficient bound, no linear truncation window and no one-factorial estimate. Removability of each finite collection of integrands and its analytic extension are proved in the finite-order marked component.

*Parameters and scope.* All symbols refer to the exact actual normalized objects in the source; the statement specifies its fixed and varying parameters. Constants and thresholds precede all uniformly controlled parameters; allowed dependencies on a fixed marking count or fixed order are stated explicitly.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The existing PsiTheory numerical intersection model remains explicit; no actual DM/WP geometric realization is constructed or silently inferred. Geometric statements use only the existing G:External.WeilPeterssonGeometry P if a geometric declaration is selected.
:::

:::proof "v5:def:finite-marked-correction-coefficients"

Definition by finite formal inversion, the exact finite endpoint insertion conversion, finite logarithm, removable coefficient integrals and finite exponentiation. For every fixed j it agrees algebraically with the coefficient of the strong all-order definition; its finite data do not require any all-order norm theorem.

:::
