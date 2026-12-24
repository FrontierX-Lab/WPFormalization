import Papers.WP.Proof.AlgebraicGeometry.ActualJointCoefficientRanges
import Papers.WP.Proof.Spectral.ActualJointPhysicalMoments
import Papers.WP.Proof.Coefficients.V5TriangularPMFBounds.FourierIdentity
import Papers.WP.Proof.Analysis.JTCriticalNonuniform
import Papers.WP.Proof.JT.ActualStringNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFourierAndEndpoints
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRatios
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointAdjacent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointBoundaries
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDiagonal
import Papers.WP.Proof.Statements
import Papers.WP.Proof.Analysis.ChainProfileIntegral
import Papers.WP.Proof.Analysis.ChainProfilePrimitive
import Papers.WP.Proof.Analysis.HKernelZeroFree
import Papers.WP.Proof.Analysis.JTCriticalReplacement
import Papers.WP.Proof.Analysis.TrigSaddle
import Papers.WP.Proof.Coefficients.AdjacentBulkSecants
import Papers.WP.Proof.Coefficients.AdjacentDiscreteSecants
import Papers.WP.Proof.Coefficients.DegreeProfileRegularity
import Papers.WP.Proof.Coefficients.InstantonCorrespondence
import Papers.WP.Proof.Coefficients.InstantonNormalization
import Papers.WP.Proof.Coefficients.OneBoundaryBracketModel
import Papers.WP.Proof.Coefficients.UniformSaddleFourier
import Papers.WP.Proof.Coefficients.UniformSaddleMean
import Papers.WP.Proof.JT.Abel
import Papers.WP.Proof.JT.StringStatement
import Papers.WP.Proof.Statements.AdjacentEndpointLimits
import Papers.WP.Proof.Statements.AdjacentLimit
import Papers.WP.Proof.Statements.BottomLogBound
import Papers.WP.Proof.Statements.BracketDifferences
import Papers.WP.Proof.Statements.ChainDefinitions
import Papers.WP.Proof.Statements.Coefficients
import Papers.WP.Proof.Statements.LogarithmicComparison
import Papers.WP.Proof.Statements.MixedLogConcavity
import Papers.WP.Proof.Statements.Parameter
import Papers.WP.Proof.Statements.QuantitativeAdjacent
import Papers.WP.Proof.Statements.TopAnchor
import Papers.WP.Proof.Statements.UniformSaddle
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.CoefficientComponents
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.CoefficientDefinitions
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.TriangularDefinitions
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.TriangularLocalLimit
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.VolumeComponents
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.VolumeDefinitions
import Verso
import VersoManual
import VersoBlueprint

/-! Generated v5 mathematical Blueprint chapter; see audit/v5/targets.json. -/

open Verso.Genre Verso.Genre.Manual Informal

set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.style.emptyLine false

#doc (Manual) "v5: All-degree coefficients and the diagonal chain" =>

# v5: All-degree coefficients and the diagonal chain

Source: paper v5. Informal statements and proof outlines below do not constitute checked Lean proofs.

:::definition "v5:eq:boundary-profile" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.boundaryFactor") (uses := "v5:def:bessel, v5:lem:parameter")
%%%
source := { document := "paper-v5", spans := #[{ page := "49", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:boundary-profile", citation := "9.23 — The density-dependent boundary profile", text := some { path := "source/arxiv-v5/09b-boundaries.tex", startLine := 8, endLine := 12 } }] }
%%%

*9.23 — The density-dependent boundary profile.*

For $`0\le Y\le y_0` and $`L\ge0`, define $`\mathfrak b_Y(L)=\int_0^1 I_0((L/\pi)\sqrt{T(Y)-\Delta(Y)s^2})\,ds`, with $`T=Y+\Delta`, $`r=2\Delta`, and the continuous critical values $`T(y_0)=y_0`, $`\Delta(y_0)=0`.

*Parameters and scope.* Y in the closed interval \[0,y0\] L nonnegative

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Genuine scalar, PMF, finite graph or measure-theoretic objects; no arbitrary paper-specific spectral/trace/interface surrogate. For the accepted auxiliary target, hypotheses remain explicit and are not the actual WP conclusions.
:::

:::proof "v5:eq:boundary-profile"

Definition; the endpoint convention is part of the object.

:::

:::proposition "v5:prop:bounded-boundaries" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.geometric_bounded_boundaries, WP.actual_bounded_boundaries, WP.actual_boundary_factor_endpoints") (uses := "v5:def:stable, v5:def:wp-volume, v5:eq:boundary-profile")
%%%
source := { document := "paper-v5", spans := #[{ page := "49", pdf := some { path := "source/paper-v5.pdf" }, anchor := "prop:bounded-boundaries", citation := "9.4 — Boundary lengths at arbitrary cusp density", text := some { path := "source/arxiv-v5/09b-boundaries.tex", startLine := 18, endLine := 36 } }] }
%%%

*9.4 — Boundary lengths at arbitrary cusp density.*

Fix an integer $`p\ge1` and a finite nonnegative length bound $`L_0`. As $`g\to\infty`, uniformly in every $`n\ge p` and $`\mathbf L\in[0,L_0]^p`, $`V_{g,n}(\mathbf L,0^{n-p})/(V_{g,n}\prod_i\mathfrak b_{Y_{n/g}}(L_i))\to1`. The endpoint factors are $`\sinh(L/2)/(L/2)` and $`I_0(j_{0,1}L/(2\pi))`, with value one at zero.

*Parameters and scope.* fixed p>=1 fixed L0>=0 g tends to infinity; n>=p unrestricted all p nonzero boundary lengths in one fixed box

*Formalization boundary.* For each fixed positive number of prescribed lengths and a fixed compact box, the threshold is uniform in the total number of cusps and all lengths in the box. The volumes use the same WP family as Theorem 1.1. Both endpoint identities include zero length.

Background links: {bpref "v5:ext:hide-thomas-bounded-boundaries"}[v5:ext:hide-thomas-bounded-boundaries].
:::

:::proof "v5:prop:bounded-boundaries" (uses := "v5:eq:boundary-endpoints, v5:eq:boundary-uniform")

Assemble the exact insertion and summable moment bound, transfer the real comparison to coefficients using the original positive convolution and local limit, treat bounded n-p separately, then replace the saddle density by n/g.

:::

:::proposition "v5:eq:boundary-uniform" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.geometric_bounded_boundaries, WP.actual_bounded_boundaries")
%%%
source := { document := "paper-v5", spans := #[{ page := "49", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:boundary-uniform", citation := "9.24 — Uniform replacement of finitely many cusps by bounded boundaries", text := some { path := "source/arxiv-v5/09b-boundaries.tex", startLine := 21, endLine := 28 } }] }
%%%

*9.24 — Uniform replacement of finitely many cusps by bounded boundaries.*

The relative error in (9.24), maximized over $`n\ge p` and the entire fixed length box, tends to zero as genus tends to infinity.

*Parameters and scope.* g,n are stable nonnegative integers; the proof uses g>=2 p is fixed >=1; n>=p 0<=Y<=y0, 0<=L\_i<=L0; x=X(Y), h=2g-2+p, k=n-p

*Formalization boundary.* The estimate uses the measured cusp volume, the actual WP volume with the remaining lengths set to zero, and the parameter for total cusp density. It includes the case with no additional cusps.
:::

:::proof "v5:eq:boundary-uniform" (uses := "v5:prop:boundary-saddle-transfer")

Use boundary-real, boundary-fourier and the same saddle local limit; include bounded additional cusp count and the final uniform density change.

:::

:::proposition "v5:eq:boundary-endpoints" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.boundary_factor_endpoints, WP.actual_boundary_factor_endpoints")
%%%
source := { document := "paper-v5", spans := #[{ page := "49", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:boundary-endpoints", citation := "9.25 — The two endpoint boundary factors", text := some { path := "source/arxiv-v5/09b-boundaries.tex", startLine := 30, endLine := 34 } }] }
%%%

*9.25 — The two endpoint boundary factors.*

$`\mathfrak b_0(L)=\sinh(L/2)/(L/2)` and $`\mathfrak b_{y_0}(L)=I_0(j_{0,1}L/(2\pi))`, continuously equal to one at $`L=0`.

*Parameters and scope.* g,n are stable nonnegative integers; the proof uses g>=2 p is fixed >=1; n>=p 0<=Y<=y0, 0<=L\_i<=L0; x=X(Y), h=2g-2+p, k=n-p

*Formalization boundary.* The first positive Bessel zero equals twice the square root of the critical parameter. Both endpoint formulas and the value one at zero length are explicit.
:::

:::proof "v5:eq:boundary-endpoints" (uses := "v5:eq:boundary-profile, v5:lem:parameter")

Expand I0 and integrate at Y=0; the critical integrand is constant.

:::

:::definition "v5:def:boundary-generating-series" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.geometricBoundaryGenerating, WP.Task2.CoefficientsWindows.geometric_boundary_generating_converges") (uses := "v5:def:wp-volume, v5:eq:H8")
%%%
source := { document := "paper-v5", spans := #[{ page := "49", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — The actual boundary-inserted generating series", text := some { path := "source/arxiv-v5/09b-boundaries.tex", startLine := 49, endLine := 54 } }] }
%%%

*The actual boundary-inserted generating series.*

$`G(x;\mathbf L)=\sum_{k\ge0}V_{g,p+k}(\mathbf L,0^k)x^k/((2\pi^2)^{3g-3+p+k}k!)`, compared with $`F(x)=\Phi_g^{(p)}(x)`.

*Parameters and scope.* g,n are stable nonnegative integers; the proof uses g>=2 p is fixed >=1; n>=p 0<=Y<=y0, 0<=L\_i<=L0; x=X(Y), h=2g-2+p, k=n-p

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Conditional numerical PsiTheory / explicitly supplied classical WP geometry and intersection realization only. No actual moduli instance or joint geometry is constructed; finite KMZ/WP polynomial data are classical normalization assumptions, not new asymptotic fields.
:::

:::proof "v5:def:boundary-generating-series"

Definition with the original WP volume normalization.

:::

:::proposition "v5:eq:boundary-insertion" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.boundaryDoubleWeight, WP.Task2.CoefficientsWindows.normalizedBoundaryInsertion, WP.Task2.CoefficientsWindows.geometric_boundary_insertion, WP.actual_boundary_generating_converges, WP.actual_boundary_insertion") (uses := "v5:def:boundary-generating-series, v5:eq:boundary-profile")
%%%
source := { document := "paper-v5", spans := #[{ page := "49", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:boundary-insertion", citation := "9.26 — Exact boundary insertion by the fixed-parameter string flow", text := some { path := "source/arxiv-v5/09b-boundaries.tex", startLine := 69, endLine := 76 } }] }
%%%

*9.26 — Exact boundary insertion by the fixed-parameter string flow.*

For $`h=2g-2+p`, $`F=\Phi_g^{(p)}`, $`t_i=L_i^2/(4\pi^2)`, the literal double series (9.26) equals $`G(X(Y);\mathbf L)/F(X(Y))`; invalid external degree tuples contribute zero and the auxiliary degrees $`\mathbf a` are unbounded.

*Parameters and scope.* g,n are stable nonnegative integers; the proof uses g>=2 p is fixed >=1; n>=p 0<=Y<=y0, 0<=L\_i<=L0; x=X(Y), h=2g-2+p, k=n-p

*Formalization boundary.* The generating series has a sum inside the critical disk. The insertion identity for the quotient holds at subcritical parameters including zero. At the critical parameter the double series gives the continuation.
:::

:::proof "v5:eq:boundary-insertion" (uses := "v5:eq:H5, v5:eq:H8, v5:eq:TL9")

Differentiate each external KW insertion before specialization, holding the string-flow parameter fixed; apply the original bracket normalization.

:::

:::proposition "v5:prop:boundary-factorial-majorant" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.boundary_all_moment_majorant, WP.Task2.CoefficientsWindows.boundary_profile_box_regular, WP.Task2.CoefficientsWindows.boundary_double_weight_sum") (uses := "v5:eq:boundary-insertion, v5:eq:boundary-profile")
%%%
source := { document := "paper-v5", spans := #[{ page := "50", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — The uniform boundary insertion moment majorant", text := some { path := "source/arxiv-v5/09b-boundaries.tex", startLine := 81, endLine := 102 } }] }
%%%

*The uniform boundary insertion moment majorant.*

Replacing all normalized brackets by one gives the product boundary profile. The same nonnegative double series weighted by any fixed polynomial in $`|\mathbf b|` is uniformly summable on the closed parameter interval and fixed length box; $`\mathfrak b_Y\ge1` and its first Y derivative is uniformly bounded.

*Parameters and scope.* g,n are stable nonnegative integers; the proof uses g>=2 p is fixed >=1; n>=p 0<=Y<=y0, 0<=L\_i<=L0; x=X(Y), h=2g-2+p, k=n-p

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Genuine scalar, PMF, finite graph or measure-theoretic objects; no arbitrary paper-specific spectral/trace/interface surrogate. For the accepted auxiliary target, hypotheses remain explicit and are not the actual WP conclusions. The boundary weight now uses the source-prescribed closed extension 2 \* Delta Y, equal to r Y on the half-open domain and zero at the critical endpoint; this corrects the Task2 definition without changing the paper domain.
:::

:::proof "v5:prop:boundary-factorial-majorant" (uses := "v5:eq:TL23")

Use the I0 series, the beta-integral identity and (a+b)!>=a!b!; apply the bracket defect bound. No boundary limit is assumed as a field.

:::

:::proposition "v5:eq:boundary-real" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.closed_parameter_boundary_real, WP.actual_boundary_insertion, WP.actual_closed_parameter_boundary_real")
%%%
source := { document := "paper-v5", spans := #[{ page := "50", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:boundary-real", citation := "9.27 — Uniform real-axis boundary comparison", text := some { path := "source/arxiv-v5/09b-boundaries.tex", startLine := 93, endLine := 97 } }] }
%%%

*9.27 — Uniform real-axis boundary comparison.*

$`G(X(Y);\mathbf L)/F(X(Y))=\prod_i\mathfrak b_Y(L_i)(1+O_{p,L_0}(g^{-1}))`, uniformly on the closed parameter interval and fixed length box.

*Parameters and scope.* g,n are stable nonnegative integers; the proof uses g>=2 p is fixed >=1; n>=p 0<=Y<=y0, 0<=L\_i<=L0; x=X(Y), h=2g-2+p, k=n-p

*Formalization boundary.* The relative error has one constant and genus threshold for the entire closed parameter interval and length box. At the critical parameter it is the estimate on the continued insertion. Below it the exact insertion identity gives the quotient.
:::

:::proof "v5:eq:boundary-real" (uses := "v5:eq:TL23, v5:eq:boundary-insertion, v5:prop:boundary-factorial-majorant")

Replace normalized brackets by one using the first-order bracket estimate and a summable factorial majorant for every fixed polynomial moment.

:::

:::proposition "v5:prop:boundary-saddle-transfer" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.geometric_boundary_saddle_mass_ratio, WP.Task2.CoefficientsWindows.geometric_bounded_boundaries, WP.actual_boundary_saddle_mass_ratio, WP.actual_bounded_boundaries")
%%%
source := { document := "paper-v5", spans := #[{ page := "50", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — The full saddle coefficient transfer for inserted boundaries", text := some { path := "source/arxiv-v5/09b-boundaries.tex", startLine := 104, endLine := 164 } }] }
%%%

*The full saddle coefficient transfer for inserted boundaries.*

At the saddle $`h\Psi(x)=n-p`, the ratio of the two centered local probabilities tends to one uniformly in the boundary box, including both parameter endpoints; bounded $`n-p` uses the fixed-cusp estimate. The resulting boundary profile may uniformly use $`Y_{n/g}`.

*Parameters and scope.* g,n are stable nonnegative integers; the proof uses g>=2 p is fixed >=1; n>=p 0<=Y<=y0, 0<=L\_i<=L0; x=X(Y), h=2g-2+p, k=n-p

*Formalization boundary.* The mass comparison is stated for arbitrary sequences satisfying the saddle equation, including zero radius and bounded added cusp counts. The measured volume estimate uses the density of the full cusp count and is uniform on the length box.
:::

:::proof "v5:prop:boundary-saddle-transfer" (uses := "v5:claim:central-limit, v5:eq:TL23, v5:eq:TL36, v5:eq:TL40, v5:eq:boundary-factor, v5:eq:boundary-fourier, v5:eq:boundary-real, v5:prop:local-limit")

Control xYprime/sqrt(DPsi), transfer real Gaussian convergence, use identical Fourier domination, split bounded and divergent cusp shifts, and compactify the density variable.

:::

:::proposition "v5:eq:boundary-fourier" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.geometric_boundary_fourier, WP.actual_boundary_generating_converges, WP.actual_boundary_fourier")
%%%
source := { document := "paper-v5", spans := #[{ page := "50", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:boundary-fourier", citation := "9.28 — Boundary-inserted Fourier domination", text := some { path := "source/arxiv-v5/09b-boundaries.tex", startLine := 115, endLine := 119 } }] }
%%%

*9.28 — Boundary-inserted Fourier domination.*

$`|G(xe^{i\theta};\mathbf L)/G(x;\mathbf L)|\le |V(xe^{i\theta})/V(x)|^h` for the actual boundary generating series and the same $`h=2g-2+p`.

*Parameters and scope.* g,n are stable nonnegative integers; the proof uses g>=2 p is fixed >=1; n>=p 0<=Y<=y0, 0<=L\_i<=L0; x=X(Y), h=2g-2+p, k=n-p

*Formalization boundary.* At every positive subcritical radius the denominator is real and positive by the real generating formula. The modulus estimate holds for every real angle with the original exponent.
:::

:::proof "v5:eq:boundary-fourier" (uses := "v5:eq:boundary-real, v5:lem:convolution")

Establish the genuine factorization G=V^h R with nonnegative convergent coefficients, then use coefficient positivity.

:::

:::definition "v5:eq:WC1" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.chainProfile") (uses := "v5:def:wp-volume, v5:lem:parameter")
%%%
source := { document := "paper-v5", spans := #[{ page := "56", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:WC1", citation := "12.1 — The continuous diagonal rate profile", text := some { path := "source/arxiv-v5/12-diagonal.tex", startLine := 22, endLine := 26 } }] }
%%%

*12.1 — The continuous diagonal rate profile.*

Define $`F(t)=\int_0^t\log(4\Delta(Y(u))/\pi^2)\,du` for $`0\le t<1`, where $`\lambda(Y(u))=2u/(1-u)`; put $`F(1)=-2\log(2x_c)`.

*Parameters and scope.* stable integer (g,n); 2g+n tends to infinity 0<=t<=1; t=lambda/(2+lambda), Y=Y\_lambda G integer tends to infinity; 0<=j<=G

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Genuine scalar, PMF, finite graph or measure-theoretic objects; no arbitrary paper-specific spectral/trace/interface surrogate. For the accepted auxiliary target, hypotheses remain explicit and are not the actual WP conclusions.
:::

:::proof "v5:eq:WC1"

The continuous endpoint is proved by the closed form, not merely imposed.

:::

:::theorem "v5:thm:chain" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.geometricNormalizedVolume, WP.Task2.CoefficientsWindows.geometric_full_diagonal_chain, WP.actual_full_diagonal_chain") (uses := "v5:def:stable, v5:def:wp-volume, v5:eq:WC1")
%%%
source := { document := "paper-v5", spans := #[{ page := "56", pdf := some { path := "source/paper-v5.pdf" }, anchor := "thm:chain", citation := "12.1 — A logarithmic rate for the full chain", text := some { path := "source/arxiv-v5/12-diagonal.tex", startLine := 29, endLine := 42 } }] }
%%%

*12.1 — A logarithmic rate for the full chain.*

Uniformly over all stable integer pairs with $`2g+n\to\infty`, $`\log(V_{g,n}/((2g+n-3)!(4\pi^2)^{2g+n-3}))=((2g+n)/2)F(n/(2g+n))+o(2g+n)`. Consequently the maximum over the entire chain $`0\le j\le G` of $`|G^{-1}\log(V_{G-j,2j}/V_{G,0})-F(j/G)|` tends to zero, including genus zero.

*Parameters and scope.* all stable g,n; no lower bound on genus the chain includes every j from 0 to G

*Formalization boundary.* `WP.actual_full_diagonal_chain` uses the measured cusp volumes on the same WP family as Theorem 1.1. The first conclusion covers every stable pair beyond one size threshold. The second includes both endpoints of the diagonal.
:::

:::proof "v5:thm:chain" (uses := "v5:eq:WC2, v5:eq:WC3")

Sum the cusp-ratio logarithms and use a bounded-variation Riemann sum when genus diverges; fixed-genus Manin-Zograf asymptotics cover the remaining subsequences. Subtract the closed normalization for the chain.

:::

:::proposition "v5:eq:WC2" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.geometricNormalizedVolume, WP.Task2.CoefficientsWindows.geometric_full_diagonal_chain, WP.actual_full_diagonal_chain")
%%%
source := { document := "paper-v5", spans := #[{ page := "56", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:WC2", citation := "12.2 — The full stable-pair logarithmic rate", text := some { path := "source/arxiv-v5/12-diagonal.tex", startLine := 31, endLine := 35 } }] }
%%%

*12.2 — The full stable-pair logarithmic rate.*

The normalized logarithm equals $`(2g+n)F(n/(2g+n))/2+o(2g+n)` uniformly over every stable pair.

*Parameters and scope.* stable integer (g,n); 2g+n tends to infinity 0<=t<=1; t=lambda/(2+lambda), Y=Y\_lambda G integer tends to infinity; 0<=j<=G

*Formalization boundary.* The first conjunct of `WP.actual_full_diagonal_chain` uses the factorial and power normalization of this equation, with one threshold in total size. No separate large-genus assumption is needed.
:::

:::proof "v5:eq:WC2" (uses := "v5:eq:WC2a, v5:eq:WC4, v5:ext:fixed-genus, v5:lem:parameter")

Combine the large-genus estimate with all fixed-genus subsequences and the continuous profile endpoint.

:::

:::proposition "v5:eq:WC3" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.geometricNormalizedVolume, WP.Task2.CoefficientsWindows.geometric_full_diagonal_chain, WP.actual_full_diagonal_chain")
%%%
source := { document := "paper-v5", spans := #[{ page := "56", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:WC3", citation := "12.3 — The entire constant-Euler-characteristic chain", text := some { path := "source/arxiv-v5/12-diagonal.tex", startLine := 37, endLine := 41 } }] }
%%%

*12.3 — The entire constant-Euler-characteristic chain.*

$`\sup_{0\le j\le G}|G^{-1}\log(V_{G-j,2j}/V_{G,0})-F(j/G)|\to0`.

*Parameters and scope.* stable integer (g,n); 2g+n tends to infinity 0<=t<=1; t=lambda/(2+lambda), Y=Y\_lambda G integer tends to infinity; 0<=j<=G

*Formalization boundary.* The second conjunct of `WP.actual_full_diagonal_chain` gives the bound for every integer index between zero and the full genus, including the planar endpoint. The finite supremum therefore obeys the same bound.
:::

:::proof "v5:eq:WC3" (uses := "v5:eq:WC2, v5:ext:fixed-cusps")

The factorial and 2g+n normalization are constant along the chain; subtract the closed entry.

:::

:::proposition "v5:eq:WC4" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Analysis.chainProfile_closed_form_parameter")
%%%
source := { document := "paper-v5", spans := #[{ page := "57", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:WC4", citation := "12.4 — Closed form and continuity of the rate profile", text := some { path := "source/arxiv-v5/12-diagonal.tex", startLine := 60, endLine := 64 } }] }
%%%

*12.4 — Closed form and continuity of the rate profile.*

$`F(t)=-2\log(2J(Y))-(1-t)\log(4\Delta(Y)/\pi^2)` for $`t=X(Y)/J(Y)`, with the continuous endpoint in WC1.

*Parameters and scope.* stable integer (g,n); 2g+n tends to infinity 0<=t<=1; t=lambda/(2+lambda), Y=Y\_lambda G integer tends to infinity; 0<=j<=G

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Genuine scalar, PMF, finite graph or measure-theoretic objects; no arbitrary paper-specific spectral/trace/interface surrogate. For the accepted auxiliary target, hypotheses remain explicit and are not the actual WP conclusions.
:::

:::proof "v5:eq:WC4" (uses := "v5:eq:SP11, v5:eq:WC1, v5:lem:parameter")

Differentiate I,J using the parameter integrals; the derivative equals the defining logarithmic integrand and the value at zero is zero.

:::

:::proposition "v5:prop:diagonal-riemann-sum" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.geometric_diagonal_accumulated_error, WP.Analysis.chain_actual_cusp_riemann_sum, WP.actual_diagonal_accumulated_error, WP.actual_large_genus_diagonal")
%%%
source := { document := "paper-v5", spans := #[{ page := "57", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Uniform Riemann sums and accumulated cusp errors", text := some { path := "source/arxiv-v5/12-diagonal.tex", startLine := 69, endLine := 97 } }] }
%%%

*Uniform Riemann sums and accumulated cusp errors.*

$`f(\lambda)=-\log(2J(Y_\lambda))` decreases from zero to a finite limit, so $`\sum_{j<n}f(j/g)=g\int_0^{n/g}f+O(1)` with the constant independent of n. Replacing the true adjacent cusp ratios costs $`O(n\varepsilon_g+1+\log(1+n/g))`.

*Parameters and scope.* stable integer (g,n); 2g+n tends to infinity 0<=t<=1; t=lambda/(2+lambda), Y=Y\_lambda G integer tends to infinity; 0<=j<=G

*Formalization boundary.* `WP.actual_diagonal_accumulated_error` bounds the error before replacing the sum by the integral. `WP.Analysis.chain_actual_cusp_riemann_sum` gives a constant independent of the cusp count. The combined large-genus estimate for the same volumes is `WP.actual_large_genus_diagonal`.
:::

:::proof "v5:prop:diagonal-riemann-sum" (uses := "v5:claim:volume-ratio-limits, v5:lem:parameter")

Use monotonicity and total variation, the exact adjacent identity, and the uniform cusp profile.

:::

:::proposition "v5:eq:WC5" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Analysis.chainProfile_primitive")
%%%
source := { document := "paper-v5", spans := #[{ page := "57", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:WC5", citation := "12.5 — The exact integral identity for the cusp logarithm", text := some { path := "source/arxiv-v5/12-diagonal.tex", startLine := 74, endLine := 79 } }] }
%%%

*12.5 — The exact integral identity for the cusp logarithm.*

For $`f(\lambda)=-\log(2J(Y_\lambda))`, $`\int_0^\lambda f(v)\,dv=(1+\lambda/2)F(\lambda/(2+\lambda))`.

*Parameters and scope.* stable integer (g,n); 2g+n tends to infinity 0<=t<=1; t=lambda/(2+lambda), Y=Y\_lambda G integer tends to infinity; 0<=j<=G

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Genuine scalar, PMF, finite graph or measure-theoretic objects; no arbitrary paper-specific spectral/trace/interface surrogate. For the accepted auxiliary target, hypotheses remain explicit and are not the actual WP conclusions.
:::

:::proof "v5:eq:WC5" (uses := "v5:eq:WC4, v5:lem:parameter")

Differentiate the closed form after the density change; check the value at zero.

:::

:::proposition "v5:eq:WC2a" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.geometric_large_genus_diagonal, WP.actual_large_genus_diagonal")
%%%
source := { document := "paper-v5", spans := #[{ page := "57", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:WC2a", citation := "12.6 — The all-cusp logarithmic rate at diverging genus", text := some { path := "source/arxiv-v5/12-diagonal.tex", startLine := 93, endLine := 97 } }] }
%%%

*12.6 — The all-cusp logarithmic rate at diverging genus.*

The WC2 formula holds uniformly over every cusp count as $`g\to\infty`.

*Parameters and scope.* stable integer (g,n); 2g+n tends to infinity 0<=t<=1; t=lambda/(2+lambda), Y=Y\_lambda G integer tends to infinity; 0<=j<=G

*Formalization boundary.* `WP.actual_large_genus_diagonal` uses a threshold in genus only. Every nonnegative cusp count is allowed beyond that threshold.
:::

:::proof "v5:eq:WC2a" (uses := "v5:eq:WC5, v5:ext:fixed-cusps, v5:prop:diagonal-riemann-sum")

The accumulated logarithmic cusp-ratio error is O(n epsilon\_g+1+log(1+n/g)); f has finite total variation, hence a uniform O(1) Riemann-sum error.

:::

:::definition "v5:def:one-boundary-coefficient-normalization" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.one_boundary_polynomial, WP.Task2.CoefficientsWindows.coefficient_dictionary") (uses := "v5:def:intersections, v5:def:wp-volume")
%%%
source := { document := "paper-v5", spans := #[{ page := "58", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Boundary coefficients, brackets and mixed intersections", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 19, endLine := 51 } }] }
%%%

*Boundary coefficients, brackets and mixed intersections.*

$`V_{g,1}(L)=\sum_{k=0}^{3g-2}a_{g,k}L^{2k}/(2k+1)!`, $`b_{g,k}=4^ka_{g,k}`, and $`J_k=\int\kappa_1^{3g-2-k}\psi_1^k`. Valid adjacent indices stop at $`k<3g-2`.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Conditional numerical PsiTheory / explicitly supplied classical WP geometry and intersection realization only. No actual moduli instance or joint geometry is constructed; finite KMZ/WP polynomial data are classical normalization assumptions, not new asymptotic fields.
:::

:::proof "v5:def:one-boundary-coefficient-normalization"

Definition with the factorial and 4^k normalization retained.

:::

:::definition "v5:eq:C1" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.trig_saddle_spec") (uses := "v5:def:one-boundary-coefficient-normalization")
%%%
source := { document := "paper-v5", spans := #[{ page := "58", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C1", citation := "13.1 — The exact-density degree saddle", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 23, endLine := 28 } }] }
%%%

*13.1 — The exact-density degree saddle.*

For every integer $`0\le k<3g-2`, the unique $`t_{g,k}\in(0,\pi)` satisfies $`(2k+1)/(2g-1)=t^2\sin t/(\sin t-t\cos t)`.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Genuine scalar, PMF, finite graph or measure-theoretic objects; no arbitrary paper-specific spectral/trace/interface surrogate. For the accepted auxiliary target, hypotheses remain explicit and are not the actual WP conclusions.
:::

:::proof "v5:eq:C1" (uses := "v5:eq:C10, v5:eq:C11, v5:prop:unscaled-kernel-positive-law")

Strict monotonicity follows from the positive tilted variance; the corrected density is essential at bounded codimension.

:::

:::proposition "v5:eq:C2" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.adjacent_limit, WP.actual_one_boundary_volume, WP.actual_adjacent_limit") (uses := "v5:def:one-boundary-coefficient-normalization, v5:eq:C1")
%%%
source := { document := "paper-v5", spans := #[{ page := "58", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C2", citation := "13.2 — Uniform adjacent coefficients, before the quantitative refinement", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 28, endLine := 33 } }] }
%%%

*13.2 — Uniform adjacent coefficients, before the quantitative refinement.*

$`\sup_{0\le k<3g-2}|(a_{g,k}/a_{g,k+1})/(4\pi^2/t_{g,k}^2)-1|\to0`.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* The uniform estimate over all admissible integers gives the stated supremum limit on the one-boundary family.
:::

:::proof "v5:eq:C2" (uses := "v5:eq:C11, v5:eq:C17, v5:eq:C19, v5:eq:C20, v5:eq:C26")

Join the interior, bottom and top regimes by compactness of k/g.

:::

:::definition "v5:eq:C3" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.coefficient_dictionary, WP.Task2.CoefficientsWindows.coefficient_adjacent_dictionary") (uses := "v5:def:one-boundary-coefficient-normalization")
%%%
source := { document := "paper-v5", spans := #[{ page := "58", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C3", citation := "13.3 — Exact mixed-intersection coefficient dictionary", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 44, endLine := 50 } }] }
%%%

*13.3 — Exact mixed-intersection coefficient dictionary.*

$`a_{g,k}=(2k+1)!!(2\pi^2)^mJ_k/m!` and $`a_{g,k}/a_{g,k+1}=2\pi^2J_k/((2k+3)(N-k)J_{k+1})`, with $`J_k=\int\kappa_1^{N-k}\psi_1^k`, not a pure-psi integral.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Conditional numerical PsiTheory / explicitly supplied classical WP geometry and intersection realization only. No actual moduli instance or joint geometry is constructed; finite KMZ/WP polynomial data are classical normalization assumptions, not new asymptotic fields.
:::

:::proof "v5:eq:C3" (uses := "v5:ext:mixed-transform")

Unpack the original WP coefficient normalization.

:::

:::definition "v5:eq:C4" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.Coefficients.oneBoundaryBracketModel_eq_unscaled") (uses := "v5:def:one-boundary-coefficient-normalization, v5:eq:H12")
%%%
source := { document := "paper-v5", spans := #[{ page := "58", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C4", citation := "13.4 — The unscaled one-marking comparison model", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 57, endLine := 61 } }] }
%%%

*13.4 — The unscaled one-marking comparison model.*

$`M_{g,k}=4^k3^h\Gamma(h)4^{-g}(2\pi^2)^m[z^m]H(z)^{-h}`, where $`H(z)=3(\sin t-t\cos t)/t^3`, $`t=\sqrt{2z}`, $`h=2g-1`, $`m=3g-2-k`.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Genuine scalar, PMF, finite graph or measure-theoretic objects; no arbitrary paper-specific spectral/trace/interface surrogate. For the accepted auxiliary target, hypotheses remain explicit and are not the actual WP conclusions.
:::

:::proof "v5:eq:C4" (uses := "v5:eq:H44")

Undo the original amplitude scaling at Y=0; no extra genus-dependent factor is present.

:::

:::proposition "v5:eq:C5" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.coefficient_model_subexponential, WP.Task2.CoefficientsWindows.joint_coefficient_model_subexponential")
%%%
source := { document := "paper-v5", spans := #[{ page := "58", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C5", citation := "13.5 — One-marking subexponential comparison", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 66, endLine := 71 } }] }
%%%

*13.5 — One-marking subexponential comparison.*

Uniformly over $`0\le k\le3g-2`, $`e^{-C\log^2(g+1)}\le b_{g,k}/M_{g,k}\le e^{C\sqrt g}` for all sufficiently large g.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* The common intersection theory gives the lower exponential bound in log²(g+1) and upper bound in √g with one constant over the entire degree interval.
:::

:::proof "v5:eq:C5" (uses := "v5:eq:C4, v5:eq:H42, v5:eq:H44")

Specialize the original harmonic comparison to one marking and Y=0.

:::

:::proposition "v5:eq:C6" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.coefficient_model_logarithmic, WP.Task2.CoefficientsWindows.joint_coefficient_model_logarithmic")
%%%
source := { document := "paper-v5", spans := #[{ page := "59", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C6", citation := "13.6 — Uniform logarithmic comparison with the coefficient model", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 74, endLine := 78 } }] }
%%%

*13.6 — Uniform logarithmic comparison with the coefficient model.*

$`\sup_{0\le k\le3g-2}g^{-1}|\log(b_{g,k}/M_{g,k})|\to0`.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* The uniform logarithmic estimate divides by genus and quantifies the cutoff before the degree. It retains the endpoint degrees.
:::

:::proof "v5:eq:C6" (uses := "v5:eq:C5")

Take logarithms in C5 and divide by g.

:::

:::proposition "v5:eq:C7" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.mixed_log_concavity, WP.Coefficients.mixedJ_ratio_monotone, WP.actual_mixedJ, WP.actual_mixed_log_concavity, WP.actual_mixedJ_ratio_monotone") (uses := "v5:def:one-boundary-coefficient-normalization")
%%%
source := { document := "paper-v5", spans := #[{ page := "59", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C7", citation := "13.7 — Log-concavity of the unnormalized mixed intersections", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 100, endLine := 103 } }] }
%%%

*13.7 — Log-concavity of the unnormalized mixed intersections.*

$`J_k^2\ge J_{k-1}J_{k+1}` for $`1\le k<N`; therefore $`q_k=J_k/J_{k+1}` is nondecreasing. This does not assume log-concavity of normalized brackets.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* The mixed intersections are evaluated on the joint geometric classes. Their log concavity gives monotone consecutive ratios on the full index interval.
:::

:::proof "v5:eq:C7" (uses := "v5:ext:nef-cotangent, v5:ext:nef-kappa-pushforward, v5:ext:nef-teissier")

Apply Khovanskii-Teissier to the nef logarithmic kappa and cotangent rational divisor classes after a finite coarse-space cover.

:::

:::proposition "v5:eq:C8" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.bracket_differences, WP.actual_one_boundary_volume, WP.actual_boundary_normalization, WP.actual_bracket_differences") (uses := "v5:def:one-boundary-coefficient-normalization")
%%%
source := { document := "paper-v5", spans := #[{ page := "59", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C8", citation := "13.8 — Absolute normalized bracket differences", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 106, endLine := 110 } }] }
%%%

*13.8 — Absolute normalized bracket differences.*

$`c_0=1`, $`0\le c_k-c_{k+1}\le C(k+1)/g` for $`0\le k<N`, where $`c_k=b_{g,k}/V_{g,1}`. These absolute inequalities cannot be divided by a tiny c\_k.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* The bracket normalization is four to the degree times the boundary coefficient. The successive differences are normalized by the measured one-cusp volume.
:::

:::proof "v5:eq:C8" (uses := "v5:ext:fixed-cusps, v5:ext:mz-bracket-difference")

Apply Mirzakhani-Zograf fixed-marking bracket differences and fixed-cusp volume ratios; treat k=0 by its fixed-degree estimate.

:::

:::proposition "v5:prop:unscaled-kernel-positive-law" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Analysis.H_inverse_coeff_pos, WP.Coefficients.unscaled_kernel_zero_free_radius, WP.Coefficients.tiltedKernelVariance_pos, WP.Coefficients.unscaledMean_strictMonoOn, WP.Analysis.densityTrig_strictAnti")
%%%
source := { document := "paper-v5", spans := #[{ page := "59", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Positive tilted kernel laws and uniqueness of the saddle", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 128, endLine := 148 } }] }
%%%

*Positive tilted kernel laws and uniqueness of the saddle.*

The reciprocal of H has strictly positive Taylor coefficients and no singularity on a neighborhood of \[0,pi^2/2\]. The law H(z)/H(zw) has positive variance; therefore the degree saddle decreases strictly from density three to zero.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Genuine scalar, PMF, finite graph or measure-theoretic objects; no arbitrary paper-specific spectral/trace/interface surrogate. For the accepted auxiliary target, hypotheses remain explicit and are not the actual WP conclusions.
:::

:::proof "v5:prop:unscaled-kernel-positive-law" (uses := "v5:ext:pringsheim")

Use the differential equation recursion for -Hprime/H and Pringsheim to exclude a smaller complex singularity.

:::

:::proposition "v5:eq:C10" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.unscaled_tilted_mean_variance") (uses := "v5:eq:C4")
%%%
source := { document := "paper-v5", spans := #[{ page := "59", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C10", citation := "13.10 — The tilted unscaled kernel mean", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 140, endLine := 146 } }] }
%%%

*13.10 — The tilted unscaled kernel mean.*

The probability generating function $`H(z)/H(zw)` has $`\mu(z)=-zH'(z)/H(z)=(3-t^2\sin t/(\sin t-t\cos t))/2` and variance $`z\mu'(z)>0`.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* The unscaled mass has sum one. Its first moment is the trigonometric mean and its centered second moment is the positive logarithmic derivative factor.
:::

:::proof "v5:eq:C10" (uses := "v5:prop:unscaled-kernel-positive-law")

Differentiate the probability generating function with positive coefficients.

:::

:::proposition "v5:eq:C11" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.exact_degree_codimension") (uses := "v5:def:one-boundary-coefficient-normalization")
%%%
source := { document := "paper-v5", spans := #[{ page := "60", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C11", citation := "13.11 — Exact dimension and codimension at the saddle", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 149, endLine := 153 } }] }
%%%

*13.11 — Exact dimension and codimension at the saddle.*

$`m/h=(3-\alpha_{g,k})/2`, so $`\alpha_{g,k}=3-2m/h` exactly.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* The exact natural codimension is converted to the displayed real ratio in the whole admissible degree range.
:::

:::proof "v5:eq:C11"

Substitute h=2g-1 and m=3g-2-k.

:::

:::proposition "v5:eq:C12" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.uniform_saddle, WP.saddleZeta, WP.unscaledCoeff, WP.unscaledMean")
%%%
source := { document := "paper-v5", spans := #[{ page := "60", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C12", citation := "13.12 — Interior logarithmic saddle coefficients", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 158, endLine := 161 } }] }
%%%

*13.12 — Interior logarithmic saddle coefficients.*

$`\log\widetilde A_m(h)=-h\log H(z)-m\log z+O(\log h)` uniformly when m/h stays in a compact subinterval of (0,3/2), at the unique saddle mu(z)=m/h.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Genuine scalar, PMF, finite graph or measure-theoretic objects; no arbitrary paper-specific spectral/trace/interface surrogate. For the accepted auxiliary target, hypotheses remain explicit and are not the actual WP conclusions.
:::

:::proof "v5:eq:C12" (uses := "v5:eq:C10, v5:ext:fourier, v5:prop:unscaled-kernel-positive-law")

Lattice Fourier inversion in the compact tilted family, with positive masses at zero and one and uniform exponential moments.

:::

:::definition "v5:eq:C13" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.linearMeshProfile, WP.Task2.CoefficientsWindows.linear_mesh_values_and_concavity") (uses := "v5:def:one-boundary-coefficient-normalization")
%%%
source := { document := "paper-v5", spans := #[{ page := "60", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C13", citation := "13.13 — Concave logarithmic mixed-intersection interpolation", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 168, endLine := 172 } }] }
%%%

*13.13 — Concave logarithmic mixed-intersection interpolation.*

Interpolate $`f_g(k/g)=g^{-1}\log(J_k/(J_Ng^{2(N-k)}))` linearly on the mesh. This interpolation is concave.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* The original register links the definition to the listed declarations. Applications must identify the realization and its normalization. The initial proof depended on unproved inputs. The original coefficient, saddle, tilted law and planar-cap series definitions, exact endpoints and quantifier order are retained. Full analytic, calibration, moment, rate and series producers are checked in audit/v5/coefficient-volume-complete. Where present, the original numerical P, IntersectionRealization and WP geometry specifications remain explicit. Only existing one-point nef and GIKM inputs occur in the proved closures; no new classical or desired-result premise is introduced, and no concrete DM/WP realization is constructed.
:::

:::proof "v5:eq:C13" (uses := "v5:eq:C7")

Definition and C7; the normalization is affine in k.

:::

:::proposition "v5:eq:C14" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.linear_mesh_profile_limit, WP.logDegreeProfile, WP.Task2.CoefficientsWindows.joint_linear_mesh_profile_limit")
%%%
source := { document := "paper-v5", spans := #[{ page := "60", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C14", citation := "13.14 — The explicit limiting concave degree profile", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 173, endLine := 180 } }] }
%%%

*13.14 — The explicit limiting concave degree profile.*

$`f(\alpha)=-2\log H(z)-(3-\alpha)\log z+(3-\alpha)\log(3-\alpha)+3\log6-\alpha\log(2\alpha)-2(3-\alpha)` at mu(z)=(3-alpha)/2; f\_g converges pointwise on (0,3).

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* The existing definition supplies the explicit profile and the realized mesh converges to it at every interior slope.
:::

:::proof "v5:eq:C14" (uses := "v5:eq:C12, v5:eq:C13, v5:eq:C3, v5:eq:C4, v5:eq:C5, v5:eq:C6, v5:ext:stirling")

Use C3-C6, C12 and Stirling; both (N-k) log g terms cancel.

:::

:::proposition "v5:eq:C15" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.exact_profile_derivative")
%%%
source := { document := "paper-v5", spans := #[{ page := "60", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C15", citation := "13.15 — Derivative of the degree profile", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 187, endLine := 190 } }] }
%%%

*13.15 — Derivative of the degree profile.*

$`f'(\alpha)=\log(z/(2\alpha(3-\alpha)))`.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* The original derivative is taken on the open interval with the unscaled saddle and the full denominator.
:::

:::proof "v5:eq:C15" (uses := "v5:eq:C10, v5:eq:C14")

The saddle equation cancels every derivative-of-z term.

:::

:::proposition "v5:eq:C16" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.interior_mixed_ratio_limit, WP.Task2.CoefficientsWindows.joint_interior_mixed_ratio_limit")
%%%
source := { document := "paper-v5", spans := #[{ page := "60", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C16", citation := "13.16 — Adjacent unnormalized intersections in the interior", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 199, endLine := 203 } }] }
%%%

*13.16 — Adjacent unnormalized intersections in the interior.*

If $`k/g\to\alpha\in(0,3)`, then $`J_k/(g^2J_{k+1})\to2\alpha(3-\alpha)/z`.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* For every interior limiting slope the mixed ratio has the stated limit after division by g² on the realized theory.
:::

:::proof "v5:eq:C16" (uses := "v5:eq:C13, v5:eq:C14, v5:eq:C15, v5:eq:C7")

Squeeze the moving adjacent slope of concave f\_g by secants on fixed intervals, take genus first, then secant length to zero.

:::

:::proposition "v5:eq:C17" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.interior_boundary_ratio_limit, WP.Task2.CoefficientsWindows.joint_interior_boundary_ratio_limit")
%%%
source := { document := "paper-v5", spans := #[{ page := "60", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C17", citation := "13.17 — Interior adjacent boundary coefficients", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 203, endLine := 207 } }] }
%%%

*13.17 — Interior adjacent boundary coefficients.*

If $`k/g\to\alpha\in(0,3)`, then $`a_{g,k}/a_{g,k+1}\to2\pi^2/z=4\pi^2/t^2`.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* The boundary ratio on the same interior sequences retains the factor 2π² and uses the unscaled saddle.
:::

:::proof "v5:eq:C17" (uses := "v5:eq:C16, v5:eq:C3")

Insert C16 into the exact dictionary C3.

:::

:::proposition "v5:eq:C18" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.top_anchor, WP.actual_one_boundary_volume, WP.actual_mixedJ, WP.actual_top_anchor")
%%%
source := { document := "paper-v5", spans := #[{ page := "61", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C18", citation := "13.18 — The exact top adjacent anchor", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 220, endLine := 226 } }] }
%%%

*13.18 — The exact top adjacent anchor.*

$`q_{N-1}=(12g^2-12g+5)/5` and $`a_{g,N-1}/a_{g,N}=2\pi^2(12g^2-12g+5)/(5(6g-3))`.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* The mixed and boundary ratios at the top degree are exact for every positive genus.
:::

:::proof "v5:eq:C18" (uses := "v5:ext:dvv, v5:ext:mixed-transform, v5:ext:one-point")

One-kappa pushforward, degree-two DVV, two string reductions and the pure one-point value; separating terms vanish by dimension. The g=1 base is checked separately.

:::

:::proposition "v5:eq:C19" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.degree_saddle_top_taylor")
%%%
source := { document := "paper-v5", spans := #[{ page := "61", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C19", citation := "13.19 — The top-density Taylor expansion", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 231, endLine := 235 } }] }
%%%

*13.19 — The top-density Taylor expansion.*

$`t^2\sin t/(\sin t-t\cos t)=3-t^2/5+O(t^4)` as t tends to zero.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* The expansion near zero keeps the quadratic coefficient and the fourth-order remainder.
:::

:::proof "v5:eq:C19" (uses := "v5:eq:C10")

Expand sine and cosine with the removable denominator.

:::

:::proposition "v5:eq:C20" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.top_positive_codimension_limits, WP.Task2.CoefficientsWindows.joint_top_positive_codimension_limits")
%%%
source := { document := "paper-v5", spans := #[{ page := "61", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C20", citation := "13.20 — All sublinear positive codimensions", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 235, endLine := 241 } }] }
%%%

*13.20 — All sublinear positive codimensions.*

For $`1\le m=o(g)`, including fixed m, $`q_{N-m}/g^2\to12/5` and $`a_{g,N-m}/a_{g,N-m+1}\sim4\pi^2g/(5m)`.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* The realized upper endpoint limit treats every eventually positive sublinear codimension, with both the 12/5 limit and the boundary ratio asymptotic.
:::

:::proof "v5:eq:C20" (uses := "v5:eq:C16, v5:eq:C18, v5:eq:C19, v5:eq:C3, v5:eq:C7")

Squeeze by an interior ratio and the exact top anchor, then send the fixed interior density to three.

:::

:::proposition "v5:eq:C21" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Coefficients.oneBoundaryBracketModel_probability")
%%%
source := { document := "paper-v5", spans := #[{ page := "61", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C21", citation := "13.21 — Exact probability representation of the coefficient model", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 262, endLine := 266 } }] }
%%%

*13.21 — Exact probability representation of the coefficient model.*

At $`z_0=\pi^2/2`, $`M_{g,k}=\pi^2\Gamma(h)(4\pi^2)^{h-1}\Pr(S_h=N-k)`, where the iid summands have generating function H(z0)/H(z0 w).

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Genuine scalar, PMF, finite graph or measure-theoretic objects; no arbitrary paper-specific spectral/trace/interface surrogate. For the accepted auxiliary target, hypotheses remain explicit and are not the actual WP conclusions.
:::

:::proof "v5:eq:C21" (uses := "v5:eq:C10, v5:eq:C4")

Substitute the exact endpoint kernel value H(z0)=3/pi^2 in C4.

:::

:::proposition "v5:eq:C22" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.bottom_tilted_mass_lower")
%%%
source := { document := "paper-v5", spans := #[{ page := "61", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C22", citation := "13.22 — Uniform tilted lower mass near the bottom mean", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 269, endLine := 273 } }] }
%%%

*13.22 — Uniform tilted lower mass near the bottom mean.*

For one fixed sufficiently small $`c_0>0`, $`\Pr(S_h=N-k)\ge cg^{-1/2}\exp(-C(k+1)^2/g)` uniformly for $`0\le k\le c_0g`.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* The tilted lower bound is uniform on a fixed positive fraction of the bottom range, with the shifted square and Gaussian prefactor.
:::

:::proof "v5:eq:C22" (uses := "v5:eq:C10, v5:ext:fourier, v5:prop:unscaled-kernel-positive-law")

Uniform exponential tilting around mean 3/2, a lattice local limit and the quadratic zero of the rate function. The displacement is k+1/2.

:::

:::proposition "v5:eq:C23" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.bottom_log_bound, WP.actual_one_boundary_volume, WP.actual_boundary_normalization, WP.actual_bottom_log_bound")
%%%
source := { document := "paper-v5", spans := #[{ page := "61", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C23", citation := "13.23 — The bottom-degree logarithmic lower comparison", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 276, endLine := 280 } }] }
%%%

*13.23 — The bottom-degree logarithmic lower comparison.*

$`0\le\log(V_{g,1}/b_{g,k})\le C\log^2(g+1)+C(k+1)^2/g` for the fixed small linear range $`0\le k\le c_0g`.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* The lower and upper logarithmic estimates use the measured one-cusp volume and include the top degree.
:::

:::proof "v5:eq:C23" (uses := "v5:eq:C21, v5:eq:C22, v5:eq:C5, v5:eq:C8, v5:eq:C9")

Combine C5, the parent upper scale C9 and the probability formula and lower mass C21-C22.

:::

:::proposition "v5:eq:C24" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.bottom_ratio_gap_block, WP.Task2.CoefficientsWindows.joint_bottom_ratio_gap_block")
%%%
source := { document := "paper-v5", spans := #[{ page := "62", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C24", citation := "13.24 — Propagation of a bottom bracket-ratio gap", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 290, endLine := 296 } }] }
%%%

*13.24 — Propagation of a bottom bracket-ratio gap.*

If rho\_k>=1+eta and delta=eta/(2(2+eta)), the exact omega\_j/omega\_k bound and monotone q\_j imply rho\_j>=1+eta/2 for k<=j<=floor((1+delta)k).

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* The realized gap estimate keeps both intermediate ratios as well as the endpoints. Positivity of both weights permits division and mixed-ratio monotonicity gives the last comparison.
:::

:::proof "v5:eq:C24" (uses := "v5:eq:C3, v5:eq:C7")

Keep omega\_k=(2k+3)(N-k) exactly; propagate q monotonicity, not monotonicity of normalized brackets.

:::

:::proposition "v5:eq:C25" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.small_and_intermediate_bottom_rates, WP.Task2.CoefficientsWindows.joint_small_and_intermediate_bottom_rates")
%%%
source := { document := "paper-v5", spans := #[{ page := "62", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C25", citation := "13.25 — The small square-root bracket window", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 303, endLine := 307 } }] }
%%%

*13.25 — The small square-root bracket window.*

For a fixed sufficiently small $`\delta_0>0`, $`\rho_k=1+O((k+1)/g)` for $`0\le k\le\delta_0\sqrt g`.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* The common bottom cutoff gives a nonnegative ratio excess bounded by a constant times (k+1)/g all the way to degree zero.
:::

:::proof "v5:eq:C25" (uses := "v5:eq:C8")

Sum the absolute bracket differences until the denominator stays bounded away from zero, then divide.

:::

:::proposition "v5:eq:C26" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.adjacent_endpoint_limits, WP.actual_one_boundary_volume, WP.actual_adjacent_endpoint_limits")
%%%
source := { document := "paper-v5", spans := #[{ page := "62", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:C26", citation := "13.26 — All bottom sublinear degrees", text := some { path := "source/arxiv-v5/13-coefficients.tex", startLine := 307, endLine := 311 } }] }
%%%

*13.26 — All bottom sublinear degrees.*

$`a_{g,k}/a_{g,k+1}\to4` whenever $`k=o(g)`.

*Parameters and scope.* g is an integer tending to infinity; N=3g-2 0<=k<=N for coefficients, 0<=k<N for adjacent ratios h=2g-1, m=N-k, alpha\_gk=(2k+1)/h, z=t^2/2

*Formalization boundary.* The bottom endpoint limit applies to every sublinear degree sequence, including bounded sequences.
:::

:::proof "v5:eq:C26" (uses := "v5:eq:C23, v5:eq:C24, v5:eq:C25")

Use C25 for tiny k; for k>log^3(g+1), a persistent positive ratio gap would contradict C23.

:::

:::proposition "v5:eq:instanton-correspondence" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Coefficients.instanton_correspondence") (uses := "v5:eq:C4")
%%%
source := { document := "paper-v5", spans := #[{ page := "62", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Ordinary WP action, residue and saddle dictionary", text := some { path := "source/arxiv-v5/13b-instanton.tex", startLine := 2, endLine := 27 } }] }
%%%

*Ordinary WP action, residue and saddle dictionary.*

With $`A_{\rm inst}(w)=(\sin(2\pi w)-2\pi w\cos(2\pi w))/(4\pi^3)=(2/3)w^3H(2\pi^2w^2)`, the residue equals $`\Gamma(h)(3/2)^h(2\pi^2)^m\widetilde A_m(h)=2\,4^{-k}M_{g,k}` when $`3h-2k-1=2m`. Its stationary equation is the exact degree equation C1.

*Parameters and scope.* g>=2, h=2g-1, 0<=k<=N=3g-2, m=N-k w is a local complex variable; t=2pi w

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Genuine scalar, PMF, finite graph or measure-theoretic objects; no arbitrary paper-specific spectral/trace/interface surrogate. For the accepted auxiliary target, hypotheses remain explicit and are not the actual WP conclusions.
:::

:::proof "v5:eq:instanton-correspondence" (uses := "v5:eq:C1, v5:eq:C4")

Direct substitution and coefficient extraction establish the local dictionary. The cited instanton contour prediction is background and is not used to prove actual coefficient ratios.

:::

:::proposition "v5:eq:jt-string-normalization" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.JT.string_normalization, WP.JT.actual_string_normalization") (uses := "v5:def:bessel")
%%%
source := { document := "paper-v5", spans := #[{ page := "63", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — JT cusp-defect string and volume normalization", text := some { path := "source/arxiv-v5/15a-jt-edge.tex", startLine := 14, endLine := 33 } }] }
%%%

*JT cusp-defect string and volume normalization.*

In the convention $`2\gamma=1`, cusp-defect weight lambda\_def satisfies the MT string equation; $`E_0=-Y/\pi^2`, $`x=2\pi^2\lambda_{\rm def}` turn it into X(Y)=x. For g>=2 the actual defect-weighted volume series equals $`(2\pi^2)^{3g-3}\Phi_g(x)`.

*Parameters and scope.* lambda\_def is cusp-defect weight and is distinct from lambda=n/g 2gamma=1, E0=-Y/pi^2, x=2pi^2 lambda\_def q=E-E0>=0; delta=y0-Y tends to zero

*Formalization boundary.* The measured marked family realizes the termwise normalization and its sum in the disk of convergence. The zero cusp term is included.
:::

:::proof "v5:eq:jt-string-normalization" (uses := "v5:def:bessel, v5:eq:H8")

Substitute the entire Bessel energy series and the free-energy definition. This is a normalization dictionary, not an all-genus summation theorem.

:::

:::proposition "v5:eq:jt-abel-critical-edge" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.JT.jt_abel_critical_edge") (uses := "v5:def:bessel")
%%%
source := { document := "paper-v5", spans := #[{ page := "63", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — JT Abel-kernel density and the cubic critical edge", text := some { path := "source/arxiv-v5/15a-jt-edge.tex", startLine := 35, endLine := 54 } }] }
%%%

*JT Abel-kernel density and the cubic critical edge.*

The displayed Abel integral equals $`\sqrt q\,K_Y(-2\pi^2q)/(2\pi)` for $`q=E-E_0\ge0`; at Y=0 it equals sinh(2 pi sqrt E)/(4 pi^2). At Y=y0 it is $`(\pi b/3)q^{3/2}+O(q^{5/2})`, b=-Xsecond(y0)>0.

*Parameters and scope.* lambda\_def is cusp-defect weight and is distinct from lambda=n/g 2gamma=1, E0=-Y/pi^2, x=2pi^2 lambda\_def q=E-E0>=0; delta=y0-Y tends to zero

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Genuine scalar, PMF, finite graph or measure-theoretic objects; no arbitrary paper-specific spectral/trace/interface surrogate. For the accepted auxiliary target, hypotheses remain explicit and are not the actual WP conclusions.
:::

:::proof "v5:eq:jt-abel-critical-edge" (uses := "v5:eq:P1, v5:lem:parameter")

Change variables u=E0+q(1-s^2), apply the actual kernel definition, and expand at the critical endpoint. The physical identification with the (2,3) model is cited background.

:::

:::proposition "v5:eq:jt-critical-action" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Analysis.jt_critical_action, WP.Analysis.jt_critical_replacement_nonuniform") (uses := "v5:def:bessel, v5:eq:PF1")
%%%
source := { document := "paper-v5", spans := #[{ page := "63", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Critical action in both endpoint coordinates", text := some { path := "source/arxiv-v5/15a-jt-edge.tex", startLine := 56, endLine := 72 } }] }
%%%

*Critical action in both endpoint coordinates.*

With delta=y0-Y and b=-Xsecond(y0)>0, $`x_c-x=(b/2)\delta^2(1+O(\delta))` and $`\mathcal Z=(2\sqrt3b/5)\delta^{5/2}(1+O(\delta))=(2^{9/4}\sqrt3/(5b^{1/4}))(x_c-x)^{5/4}(1+O(\sqrt{x_c-x}))`. Keeping only the leading power need not be uniform in joint large-genus limits.

*Parameters and scope.* lambda\_def is cusp-defect weight and is distinct from lambda=n/g 2gamma=1, E0=-Y/pi^2, x=2pi^2 lambda\_def q=E-E0>=0; delta=y0-Y tends to zero

*Formalization boundary.* The additional theorem proves failure of uniform relative approximation arbitrarily near the endpoint. The original critical action statement and its hypotheses are retained.

Background links: {bpref "v5:thm:full-expansion"}[v5:thm:full-expansion].
:::

:::proof "v5:eq:jt-critical-action" (uses := "v5:lem:parameter")

Use the parameter endpoint expansions and action integral. No double-scaled all-genus sum is asserted.

:::

:::theorem "v5:thm:quantitative-coefficient" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.quantitative_adjacent, WP.actual_one_boundary_volume, WP.actual_quantitative_adjacent") (uses := "v5:def:one-boundary-coefficient-normalization, v5:eq:C1")
%%%
source := { document := "paper-v5", spans := #[{ page := "155", pdf := some { path := "source/paper-v5.pdf" }, anchor := "thm:quantitative-coefficient", citation := "F.1 — Quantitative adjacent ratios", text := some { path := "source/arxiv-v5/appE-adjacent-rate.tex", startLine := 14, endLine := 31 } }] }
%%%

*F.1 — Quantitative adjacent ratios.*

For one constant C and all sufficiently large g, the relative adjacent ratio error is at most $`Cg^{-1/8}` simultaneously for every integer $`0\le k<3g-2`. For each fixed $`\varepsilon\in(0,3)`, the supremum over $`\varepsilon g\le k<3g-2` is at most $`C_\varepsilon g^{-1/4}`. Both include bounded positive codimension.

*Parameters and scope.* g integer large, N=3g-2, h=2g-1, m=N-k 0<=k<N; quantitative away-bottom range epsilon\*g<=k<N with fixed epsilon in (0,3) For the triangular lemma: h copies of a row-dependent N-valued law, z\_h>0, |m-hmu1|<=1 and h\*z\_h tends to infinity

*Formalization boundary.* Both rates hold on the actual one-boundary coefficients. The bulk constant may depend on the fixed lower density.
:::

:::proof "v5:thm:quantitative-coefficient" (uses := "v5:eq:QC1, v5:eq:QC2")

Use the endpoint-uniform log model and concavity; choose secant lengths g^(5/8) or g^(3/4), retain the top anchor and codimension exactly, then quantify the propagated bottom gap.

:::

:::proposition "v5:eq:QC1" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.quantitative_adjacent, WP.actual_one_boundary_volume, WP.actual_quantitative_adjacent")
%%%
source := { document := "paper-v5", spans := #[{ page := "155", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:QC1", citation := "F.1 — A uniform one-eighth-power adjacent-ratio error", text := some { path := "source/arxiv-v5/appE-adjacent-rate.tex", startLine := 16, endLine := 21 } }] }
%%%

*F.1 — A uniform one-eighth-power adjacent-ratio error.*

The full valid adjacent-index relative error is bounded by C g^(-1/8).

*Parameters and scope.* g integer large, N=3g-2, h=2g-1, m=N-k 0<=k<N; quantitative away-bottom range epsilon\*g<=k<N with fixed epsilon in (0,3) For the triangular lemma: h copies of a row-dependent N-valued law, z\_h>0, |m-hmu1|<=1 and h\*z\_h tends to infinity

*Formalization boundary.* The one-eighth rate holds over the entire degree range, including zero.
:::

:::proof "v5:eq:QC1" (uses := "v5:eq:C10, v5:eq:C11, v5:eq:C25, v5:eq:QC6, v5:eq:QC7, v5:eq:QC8")

Assemble the quantitative secant and bottom estimates.

:::

:::proposition "v5:eq:QC2" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.quantitative_adjacent, WP.actual_one_boundary_volume, WP.actual_quantitative_adjacent")
%%%
source := { document := "paper-v5", spans := #[{ page := "155", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:QC2", citation := "F.2 — The quarter-power rate away from the bottom", text := some { path := "source/arxiv-v5/appE-adjacent-rate.tex", startLine := 23, endLine := 28 } }] }
%%%

*F.2 — The quarter-power rate away from the bottom.*

For every fixed epsilon in (0,3), the error is bounded by C\_epsilon g^(-1/4) over epsilon g<=k<N.

*Parameters and scope.* g integer large, N=3g-2, h=2g-1, m=N-k 0<=k<N; quantitative away-bottom range epsilon\*g<=k<N with fixed epsilon in (0,3) For the triangular lemma: h copies of a row-dependent N-valued law, z\_h>0, |m-hmu1|<=1 and h\*z\_h tends to infinity

*Formalization boundary.* For each fixed lower density between zero and three the one-quarter estimate is uniform above that density.
:::

:::proof "v5:eq:QC2" (uses := "v5:eq:QC6, v5:eq:QC7")

Use secant length floor(g^(3/4)), retaining the one-sided top anchor.

:::

:::definition "v5:def:regularized-degree-saddle" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.regularized_saddle_analytic_extensions, WP.saddleZeta, WP.Coefficients.saddleChi") (uses := "v5:eq:C10, v5:eq:C4")
%%%
source := { document := "paper-v5", spans := #[{ page := "156", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — The analytic inverse saddle and regularized endpoint ratio", text := some { path := "source/arxiv-v5/appE-adjacent-rate.tex", startLine := 49, endLine := 66 } }] }
%%%

*The analytic inverse saddle and regularized endpoint ratio.*

$`\zeta` inverts mu on \[0,3/2\], zeta(0)=0, and $`\chi(u)=u/\zeta(u)`, chi(0)=1/5, is positive analytic near the closed interval.

*Parameters and scope.* g integer large, N=3g-2, h=2g-1, m=N-k 0<=k<N; quantitative away-bottom range epsilon\*g<=k<N with fixed epsilon in (0,3) For the triangular lemma: h copies of a row-dependent N-valued law, z\_h>0, |m-hmu1|<=1 and h\*z\_h tends to infinity

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The original coefficient, saddle, tilted law and planar-cap series definitions, exact endpoints and quantifier order are retained. Full analytic, calibration, moment, rate and series producers are checked in audit/v5/coefficient-volume-complete. Where present, the original numerical P, IntersectionRealization and WP geometry specifications remain explicit. Only existing one-point nef and GIKM inputs occur in the proved closures; no new classical or desired-result premise is introduced, and no concrete DM/WP realization is constructed.
:::

:::proof "v5:def:regularized-degree-saddle"

The inverse function theorem at zero uses mu(z)=z/5+O(z^2), and muprime stays positive.

:::

:::proposition "v5:eq:QC3" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.degree_profile_regularized_bounds, WP.Task2.CoefficientsWindows.regularized_saddle_analytic_extensions, WP.Coefficients.adjacentProfileQ")
%%%
source := { document := "paper-v5", spans := #[{ page := "156", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:QC3", citation := "F.3 — The regularized saddle slope and its derivative bound", text := some { path := "source/arxiv-v5/appE-adjacent-rate.tex", startLine := 59, endLine := 64 } }] }
%%%

*F.3 — The regularized saddle slope and its derivative bound.*

$`\mathfrak q(\alpha)=4\alpha\chi((3-\alpha)/2)`, $`f'=-\log\mathfrak q`, $`|f''(\alpha)|\le C(1+\alpha^{-1})`; chi is positive analytic up to both endpoints and q(3)=12/5.

*Parameters and scope.* g integer large, N=3g-2, h=2g-1, m=N-k 0<=k<N; quantitative away-bottom range epsilon\*g<=k<N with fixed epsilon in (0,3) For the triangular lemma: h copies of a row-dependent N-valued law, z\_h>0, |m-hmu1|<=1 and h\*z\_h tends to infinity

*Formalization boundary.* The regularized profile, within-derivative identity and derivative bound include the endpoint 3. The saddle extension supplies the analytic factors.
:::

:::proof "v5:eq:QC3" (uses := "v5:def:regularized-degree-saddle, v5:eq:C15")

Use the positive analytic inverse mu and the derivative C15.

:::

:::lemma_ "v5:rev:lem:triangular-local-limit" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.TriangularHypotheses, WP.Task2.CoefficientsWindows.variance_two_atom_lower, WP.Task2.CoefficientsWindows.triangular_local_limit_uniform") (uses := "v5:rev:eq:tll-hypotheses")
%%%
source := { document := "paper-v5", spans := #[{ page := "156", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem:triangular-local-limit", citation := "F.2 — Triangular local limit", text := some { path := "source/arxiv-v5/appE-adjacent-rate.tex", startLine := 73, endLine := 91 } }] }
%%%

*F.2 — Triangular local limit.*

For each h, let S\_h sum h iid nonnegative integer variables with characteristic function phi\_1, mean mu\_1 and variance Var\_1. With fixed c,C>0 suppose a scale z\_h>0 gives $`p_0p_1\ge cz_h`, $`\mathrm{Var}_1\le Cz_h`, no zeros of phi\_1 on \[-pi,pi\], and $`\sup|\partial_\theta^3\log\phi_1|\le Cz_h`. Then $`\mathrm{Var}_1\ge p_0p_1` and, uniformly for $`|m-h\mu_1|\le1` as hz\_h tends to infinity, $`\Pr(S_h=m)=(2\pi h\mathrm{Var}_1)^{-1/2}(1+o(1))`.

*Parameters and scope.* g integer large, N=3g-2, h=2g-1, m=N-k 0<=k<N; quantitative away-bottom range epsilon\*g<=k<N with fixed epsilon in (0,3) For the triangular lemma: h copies of a row-dependent N-valued law, z\_h>0, |m-hmu1|<=1 and h\*z\_h tends to infinity

*Formalization boundary.* The probability mass function, iid convolution, moments and logarithmic lift satisfy the stated uniform quantifiers. The common threshold depends on the fixed constants and the tolerance.
:::

:::proof "v5:rev:lem:triangular-local-limit" (uses := "v5:rev:eq:tll-conclusion, v5:rev:eq:tll-fourier")

Prove the p0p1 Fourier contraction and variance lower bound, Taylor-expand a continuous nonvanishing logarithm, rescale Fourier inversion, and dominate by one Gaussian depending only on c,C.

:::

:::definition "v5:rev:eq:tll-hypotheses" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.TriangularHypotheses") (uses := "v5:ext:fourier")
%%%
source := { document := "paper-v5", spans := #[{ page := "156", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:eq:tll-hypotheses", citation := "F.4 — Uniform triangular-array hypotheses", text := some { path := "source/arxiv-v5/appE-adjacent-rate.tex", startLine := 80, endLine := 83 } }] }
%%%

*F.4 — Uniform triangular-array hypotheses.*

The exact p0p1, variance and third logarithmic-derivative bounds in F.4 use a single pair c,C.

*Parameters and scope.* g integer large, N=3g-2, h=2g-1, m=N-k 0<=k<N; quantitative away-bottom range epsilon\*g<=k<N with fixed epsilon in (0,3) For the triangular lemma: h copies of a row-dependent N-valued law, z\_h>0, |m-hmu1|<=1 and h\*z\_h tends to infinity

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Genuine scalar, PMF, finite graph or measure-theoretic objects; no arbitrary paper-specific spectral/trace/interface surrogate. For the accepted auxiliary target, hypotheses remain explicit and are not the actual WP conclusions.
:::

:::proof "v5:rev:eq:tll-hypotheses"

Hypothesis package only; it is not a proof of the LLT.

:::

:::proposition "v5:rev:eq:tll-conclusion" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.TriangularHypotheses, WP.Task2.CoefficientsWindows.variance_two_atom_lower, WP.Task2.CoefficientsWindows.triangular_local_limit_uniform") (uses := "v5:rev:eq:tll-hypotheses")
%%%
source := { document := "paper-v5", spans := #[{ page := "156", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:eq:tll-conclusion", citation := "F.5 — The uniform central triangular local mass", text := some { path := "source/arxiv-v5/appE-adjacent-rate.tex", startLine := 86, endLine := 88 } }] }
%%%

*F.5 — The uniform central triangular local mass.*

$`\Pr(S_h=m)=(2\pi h\mathrm{Var}_1)^{-1/2}(1+o(1))` for |m-hmu\_1|<=1 as hz tends to infinity, uniformly with fixed c,C.

*Parameters and scope.* g integer large, N=3g-2, h=2g-1, m=N-k 0<=k<N; quantitative away-bottom range epsilon\*g<=k<N with fixed epsilon in (0,3) For the triangular lemma: h copies of a row-dependent N-valued law, z\_h>0, |m-hmu1|<=1 and h\*z\_h tends to infinity

*Formalization boundary.* The triangular law gives the relative point probability uniformly for every integer within distance one of the mean, with the variance of that law.
:::

:::proof "v5:rev:eq:tll-conclusion" (uses := "v5:ext:fourier, v5:rev:eq:tll-fourier")

Fourier inversion, the local Taylor expansion and the common Gaussian domination.

:::

:::proposition "v5:rev:eq:tll-fourier" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.two_atom_fourier_contraction, WP.Task2.CoefficientsWindows.law_fourier_pair_identities")
%%%
source := { document := "paper-v5", spans := #[{ page := "156", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:eq:tll-fourier", citation := "F.6 — The two-point characteristic-function contraction", text := some { path := "source/arxiv-v5/appE-adjacent-rate.tex", startLine := 95, endLine := 99 } }] }
%%%

*F.6 — The two-point characteristic-function contraction.*

$`|\varphi_1(\theta)|^2\le1-2p_0p_1(1-\cos\theta)` for every real theta.

*Parameters and scope.* g integer large, N=3g-2, h=2g-1, m=N-k 0<=k<N; quantitative away-bottom range epsilon\*g<=k<N with fixed epsilon in (0,3) For the triangular lemma: h copies of a row-dependent N-valued law, z\_h>0, |m-hmu1|<=1 and h\*z\_h tends to infinity

*Formalization boundary.* The ordered-pair sums of the cosine and its complement give the squared norm and its deficit. The two-atom estimate bounds the same characteristic function for every real frequency.
:::

:::proof "v5:rev:eq:tll-fourier" (uses := "v5:ext:fourier")

Expand the squared norm as a double expectation of cosine; every term 1-cos is nonnegative.

:::

:::lemma_ "v5:lem:uniform-saddle" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.uniform_saddle, WP.saddleZeta, WP.unscaledCoeff, WP.unscaledMean")
%%%
source := { document := "paper-v5", spans := #[{ page := "157", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:uniform-saddle", citation := "F.3 — Endpoint-uniform saddle estimate", text := some { path := "source/arxiv-v5/appE-adjacent-rate.tex", startLine := 128, endLine := 135 } }] }
%%%

*F.3 — Endpoint-uniform saddle estimate.*

One constant C works for every positive integer h and integer $`0\le m\le3h/2`: at z=zeta(m/h), $`|\log\widetilde A_m(h)+h\log H(z)+m\log z|\le C\log(h+1)`, with m=0 interpreted continuously.

*Parameters and scope.* g integer large, N=3g-2, h=2g-1, m=N-k 0<=k<N; quantitative away-bottom range epsilon\*g<=k<N with fixed epsilon in (0,3) For the triangular lemma: h copies of a row-dependent N-valued law, z\_h>0, |m-hmu1|<=1 and h\*z\_h tends to infinity

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Genuine scalar, PMF, finite graph or measure-theoretic objects; no arbitrary paper-specific spectral/trace/interface surrogate. For the accepted auxiliary target, hypotheses remain explicit and are not the actual WP conclusions.
:::

:::proof "v5:lem:uniform-saddle" (uses := "v5:eq:C10, v5:eq:C4, v5:prop:unscaled-kernel-positive-law, v5:rev:lem:triangular-local-limit")

The exact tilted identity reduces to a uniform c/sqrt(m+1) lower bound. Use the triangular LLT at m/h->0,m->infinity, the compact tilted family away from zero, and the positive Poisson central limit for fixed m.

:::

:::proposition "v5:eq:QC4" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.uniform_saddle, WP.saddleZeta, WP.unscaledCoeff, WP.unscaledMean")
%%%
source := { document := "paper-v5", spans := #[{ page := "157", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:QC4", citation := "F.7 — Endpoint-uniform logarithmic saddle estimate", text := some { path := "source/arxiv-v5/appE-adjacent-rate.tex", startLine := 131, endLine := 134 } }] }
%%%

*F.7 — Endpoint-uniform logarithmic saddle estimate.*

The entire 0<=m<=3h/2 saddle log coefficient has O(log(h+1)) error, with the zero endpoint continuous.

*Parameters and scope.* g integer large, N=3g-2, h=2g-1, m=N-k 0<=k<N; quantitative away-bottom range epsilon\*g<=k<N with fixed epsilon in (0,3) For the triangular lemma: h copies of a row-dependent N-valued law, z\_h>0, |m-hmu1|<=1 and h\*z\_h tends to infinity

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Genuine scalar, PMF, finite graph or measure-theoretic objects; no arbitrary paper-specific spectral/trace/interface surrogate. For the accepted auxiliary target, hypotheses remain explicit and are not the actual WP conclusions.
:::

:::proof "v5:eq:QC4" (uses := "v5:lem:uniform-saddle")

Apply the independently stated F.3 result.

:::

:::lemma_ "v5:lem:log-comparison" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.logarithmic_comparison, WP.actual_logarithmic_comparison")
%%%
source := { document := "paper-v5", spans := #[{ page := "157", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:log-comparison", citation := "F.4 — Logarithmic comparison up to the endpoints", text := some { path := "source/arxiv-v5/appE-adjacent-rate.tex", startLine := 182, endLine := 188 } }] }
%%%

*F.4 — Logarithmic comparison up to the endpoints.*

For one constant C, $`\max_{0\le k\le3g-2}|G_g(k)-gf(k/g)|\le C\sqrt g`, including both degree endpoints.

*Parameters and scope.* g integer large, N=3g-2, h=2g-1, m=N-k 0<=k<N; quantitative away-bottom range epsilon\*g<=k<N with fixed epsilon in (0,3) For the triangular lemma: h copies of a row-dependent N-valued law, z\_h>0, |m-hmu1|<=1 and h\*z\_h tends to infinity

*Formalization boundary.* The logarithmic comparison is uniform up to both endpoints. Its constant is fixed before genus and degree and the profile is evaluated at the degree divided by genus.
:::

:::proof "v5:lem:log-comparison" (uses := "v5:eq:C14, v5:eq:C3, v5:eq:C4, v5:eq:C5, v5:ext:stirling, v5:lem:uniform-saddle")

Apply the exact model, C5 and the endpoint-uniform saddle. Shift (h,m) by bounded amounts using the stationary-action derivatives; their logarithmic singularity is integrable. Uniform Stirling leaves O(log g), dominated by the true/model O(sqrt g) error.

:::

:::proposition "v5:eq:QC5" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.logarithmic_comparison, WP.actual_logarithmic_comparison")
%%%
source := { document := "paper-v5", spans := #[{ page := "157", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:QC5", citation := "F.8 — Endpoint-uniform logarithmic true/model comparison", text := some { path := "source/arxiv-v5/appE-adjacent-rate.tex", startLine := 184, endLine := 187 } }] }
%%%

*F.8 — Endpoint-uniform logarithmic true/model comparison.*

The entire degree mesh differs from g f(k/g) by at most C sqrt g.

*Parameters and scope.* g integer large, N=3g-2, h=2g-1, m=N-k 0<=k<N; quantitative away-bottom range epsilon\*g<=k<N with fixed epsilon in (0,3) For the triangular lemma: h copies of a row-dependent N-valued law, z\_h>0, |m-hmu1|<=1 and h\*z\_h tends to infinity

*Formalization boundary.* The same square-root constant works for every genus at least one and every degree from zero through the top degree. The integer maximum is over precisely these indices.
:::

:::proof "v5:eq:QC5" (uses := "v5:lem:log-comparison")

Apply the independently stated F.4 result.

:::

:::proposition "v5:eq:QC6" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Coefficients.adjacentLogRatio_full_bulk_secant_bound, WP.Coefficients.joint_adjacentLogRatio_full_bulk_secant_bound")
%%%
source := { document := "paper-v5", spans := #[{ page := "158", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:QC6", citation := "F.9 — Quantitative concavity secants including the top", text := some { path := "source/arxiv-v5/appE-adjacent-rate.tex", startLine := 263, endLine := 267 } }] }
%%%

*F.9 — Quantitative concavity secants including the top.*

For integer $`1\le k<N` and integer $`\ell\ge1` with $`\ell\le k/2`, $`|\log(q_k/(g^2\mathfrak q(k/g)))|\le C(\sqrt g/\ell+\ell/k)`. If $`k+\ell\le N`, use both concavity secants; if $`k+\ell>N`, use the lower secant and the exact top anchor instead. The constant is uniform over these ranges for sufficiently large g.

*Parameters and scope.* g integer large, N=3g-2, h=2g-1, m=N-k 0<=k<N; quantitative away-bottom range epsilon\*g<=k<N with fixed epsilon in (0,3) For the triangular lemma: h copies of a row-dependent N-valued law, z\_h>0, |m-hmu1|<=1 and h\*z\_h tends to infinity

*Formalization boundary.* The adjacent logarithmic ratio on the common realized theory satisfies the bulk secant estimate throughout the stated range. The same constant controls both error terms for every admissible triple.
:::

:::proof "v5:eq:QC6" (uses := "v5:eq:C18, v5:eq:C7, v5:eq:QC3, v5:eq:QC5")

Concavity bounds adjacent slopes by secants; QC3 controls curvature and QC5 controls the log error.

:::

:::proposition "v5:eq:QC7" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.exact_codimension_prediction_calibration")
%%%
source := { document := "paper-v5", spans := #[{ page := "158", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:QC7", citation := "F.10 — Codimension-exact conversion back to boundary coefficients", text := some { path := "source/arxiv-v5/appE-adjacent-rate.tex", startLine := 292, endLine := 297 } }] }
%%%

*F.10 — Codimension-exact conversion back to boundary coefficients.*

$`(2k+3)m/z_{g,k}=(2k+3)h\chi(m/h)=g^2\mathfrak q(k/g)(1+O(k^{-1}+g^{-1}))`, uniformly for k>=1 including m=1.

*Parameters and scope.* g integer large, N=3g-2, h=2g-1, m=N-k 0<=k<N; quantitative away-bottom range epsilon\*g<=k<N with fixed epsilon in (0,3) For the triangular lemma: h copies of a row-dependent N-valued law, z\_h>0, |m-hmu1|<=1 and h\*z\_h tends to infinity

*Formalization boundary.* The identity uses the exact codimension and the relative error is controlled by both 1/k and 1/g.
:::

:::proof "v5:eq:QC7" (uses := "v5:def:regularized-degree-saddle, v5:eq:C11, v5:eq:C3, v5:eq:QC3")

Use m/h exactly and bounded logarithmic derivative of chi on its closed interval.

:::

:::proposition "v5:eq:QC8" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.Task2.CoefficientsWindows.small_and_intermediate_bottom_rates, WP.Task2.CoefficientsWindows.joint_small_and_intermediate_bottom_rates")
%%%
source := { document := "paper-v5", spans := #[{ page := "159", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:QC8", citation := "F.11 — The quantified intermediate-bottom ratio gap", text := some { path := "source/arxiv-v5/appE-adjacent-rate.tex", startLine := 311, endLine := 316 } }] }
%%%

*F.11 — The quantified intermediate-bottom ratio gap.*

$`0\le\rho_k-1\le C(\log(g+1)/\sqrt k+\sqrt{k/g}+1/k)` for delta0 sqrt g<=k<=g^(3/4).

*Parameters and scope.* g integer large, N=3g-2, h=2g-1, m=N-k 0<=k<N; quantitative away-bottom range epsilon\*g<=k<N with fixed epsilon in (0,3) For the triangular lemma: h copies of a row-dependent N-valued law, z\_h>0, |m-hmu1|<=1 and h\*z\_h tends to infinity

*Formalization boundary.* The second range uses the same cutoff as the first. All three terms of the upper bound are retained through g^(3/4).
:::

:::proof "v5:eq:QC8" (uses := "v5:eq:C23, v5:eq:C24, v5:eq:C7")

First rule out rho>=2 by gap propagation, then propagate eta=rho-1 over eta k/6 indices and compare c eta^2 k to the lower log bound.

:::
