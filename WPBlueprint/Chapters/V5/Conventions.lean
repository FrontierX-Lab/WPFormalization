import Papers.WP.Proof.Statements
import Papers.WP.Proof.External.HyperbolicCurveGeometry
import Papers.WP.Proof.External.V5WeilPeterssonMass
import Papers.WP.Proof.External.WeilPeterssonGeometry
import Papers.WP.Proof.Probability.V5PointMeasureStatements
import Papers.WP.Proof.Probability.V5RadonSeparable
import Papers.WP.Proof.Probability.V5RadonVague
import Papers.WP.Proof.Probability.V5SignedRadonVague
import Papers.WP.Proof.Spectral.V5ActualLaplacian
import Papers.WP.Proof.Spectral.V5FiniteAreaSpectralStatements
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges
import Papers.WP.Proof.Spectral.V5LowEnergyCarrier
import Papers.WP.Proof.Spectral.V5UnboundedSpectrum
import Papers.WP.Proof.Statements.Basic
import Verso
import VersoManual
import VersoBlueprint

/-! Generated v5 mathematical Blueprint chapter; see audit/v5/targets.json. -/

open Verso.Genre Verso.Genre.Manual Informal

set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.style.emptyLine false

#doc (Manual) "v5: Mathematical objects and conventions" =>

# v5: Mathematical objects and conventions

Source: paper v5. Informal statements and proof outlines below do not constitute checked Lean proofs.

:::definition "v5:def:stable" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.Stable, WP.complexity, WP.dimension, WP.V5.Conventions.stable_iff_integer, WP.V5.Conventions.complexity_cast_integer, WP.V5.Conventions.dimension_cast_integer")
%%%
source := { document := "paper-v5", spans := #[{ page := "4", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Stable topological types and dimension", text := some { path := "source/arxiv-v5/01-introduction.tex", startLine := 3, endLine := 11 } }, { citation := "Source convention or proof step — Stable topological types and dimension", text := some { path := "source/arxiv-v5/04-amplitudes.tex", startLine := 24, endLine := 33 } }] }
%%%

*Stable topological types and dimension.*

Let $`g,n\in\mathbb N`. A type is stable when $`2g-2+n>0`, with the arithmetic interpreted in the integers. Put $`h=2g-2+n` and $`N=3g-3+n`. Boundary and cusp labels are $`1,\ldots,n`; $`n=0` is allowed where the source includes closed surfaces. Unless explicitly specified otherwise, unstable factors are zero. This convention does not erase the separately specified genus-zero initial derivatives in the generating-function recursions.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Actual explicit arithmetic or numerical postprocessing; the numerical Gevrey remainder remains an explicit premise.
:::

:::proof "v5:def:stable"

This fixes the original mathematical objects and conventions. Constructing their Lean realization is a separate obligation; an abstract interface is not that construction.

:::

:::definition "v5:def:wp-volume" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.External.WeilPeterssonGeometry, WP.External.wpVolume, WP.External.cuspVolume") (uses := "v5:def:stable")
%%%
source := { document := "paper-v5", spans := #[{ page := "4", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Actual Weil–Petersson moduli spaces and orbifold volumes", text := some { path := "source/arxiv-v5/01-introduction.tex", startLine := 3, endLine := 18 } }] }
%%%

*Actual Weil–Petersson moduli spaces and orbifold volumes.*

For a stable type and $`\mathbf L\in[0,\infty)^n`, $`\mathcal M_{g,n}(\mathbf L)` is the moduli orbifold of connected oriented hyperbolic surfaces of genus $`g` with $`n` labelled geodesic boundaries of those lengths; length zero denotes a cusp. Use the actual Weil–Petersson symplectic form and orbifold integration:

$$`V_{g,n}(\mathbf L)=\frac{1}{N!}\int_{\mathcal M_{g,n}(\mathbf L)}\omega_{\mathrm{WP}}^{N},\qquad V_{g,n}=V_{g,n}(\mathbf0),\quad N=3g-3+n.`

The generic stabilizer is included in this convention, in particular the order-two factor at $`(g,n)=(1,1)`. Neither an arbitrary nonnegative function nor a list of volume-ratio axioms constructs this geometric volume.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The exact abstract classical cohomology/WP realization and its same-family orbifold measure remain explicit data; no concrete moduli construction or actual symplectic realization is asserted.
:::

:::proof "v5:def:wp-volume"

This fixes the original mathematical objects and conventions. Constructing their Lean realization is a separate obligation; an abstract interface is not that construction.

:::

:::definition "v5:def:low-spectrum" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Task2.CriticalMoving.ActualOperator.LowEnergy, WP.V5.Task2.CriticalMoving.ActualOperator.lowEnergyMeasure, WP.V5.Task2.CriticalMoving.ActualOperator.lowSpectrum, WP.V5.Task2.CriticalMoving.PartialSpectral.eigenspace, WP.V5.Task2.CriticalMoving.PartialSpectral.multiplicity, WP.V5.Task2.CriticalMoving.ActualOperator.lowSpectrum_eq_pde, WP.V5.Task2.CriticalMoving.ActualOperator.finite_area_lowSpectrum_finite") (uses := "v5:def:point-process, v5:ext:finite-area-laplacian")
%%%
source := { document := "paper-v5", spans := #[{ page := "12", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Positive low-spectrum counting measure with multiplicity", text := some { path := "source/arxiv-v5/01-introduction.tex", startLine := 120, endLine := 128 } }, { citation := "Source convention or proof step — Positive low-spectrum counting measure with multiplicity", text := some { path := "source/arxiv-v5/14d-critical-eigenvalues.tex", startLine := 64, endLine := 70 } }] }
%%%

*Positive low-spectrum counting measure with multiplicity.*

For an actual finite-area cusped surface $`X`, let $`\lambda_j(X)` be the subquarter discrete eigenvalues of the nonnegative Laplace–Beltrami operator, counted with multiplicity. The positive low-spectrum measure is denoted by $`\Xi_X` (also $`\mu_X^{<1/4}`):

$$`\Xi_X=\mu_X^{<1/4}=\sum_{0<\lambda_j(X)<1/4}\delta_{\lambda_j(X)}`

on $`[0,1/4)`. The zero eigenvalue and the threshold $`1/4` are excluded. Both cuspidal and residual eigenvalues are counted until a theorem proves an exclusion. Restrictions to compact energy windows, normalized measures and moving deficit processes are defined separately; changing the ambient interval does not insert an atom at zero.

The actual map from moduli space to this measure space must be proved measurable. Absence of a zero atom before taking a limit does not itself exclude a zero atom in a vague limit.

*Formalization boundary.* The original register links the definition to the listed declarations. Applications must identify the realization and its normalization. The initial proof depended on unproved inputs. Exact full-multiplicity actual quotient low spectrum. LowEnergy is \[0,1/4); zero has weight zero; threshold excluded; no cusp/residual projection is applied. The real-line measure and exact source interval carrier are separately provided. Actual subgroup Gamma with the public discrete free action; proof hC of single-valuedness of the specified closed PDE graph. The graph and operator data do not vary with this proof. Remaining joint obligation: Same actual Gamma/area as the surface chosen in the WP moduli family; measurability of that family of low measures is not supplied.
:::

:::proof "v5:def:low-spectrum" (uses := "v5:ext:finite-area-laplacian")

This fixes the original mathematical objects and conventions. Constructing their Lean realization is a separate obligation; an abstract interface is not that construction.

:::

:::definition "v5:def:spectral-gap" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Task2.CriticalMoving.ActualOperator.constants, WP.V5.Task2.CriticalMoving.ActualOperator.meanZero, WP.V5.Task2.CriticalMoving.PartialSpectral.IsResolventAt, WP.V5.Task2.CriticalMoving.PartialSpectral.part, WP.V5.Task2.CriticalMoving.PartialSpectral.spectralBottomOn, WP.V5.Task2.CriticalMoving.ActualOperator.spectralGap, WP.V5.Task2.CriticalMoving.ActualOperator.finite_area_noncompact_gap") (uses := "v5:ext:finite-area-laplacian")
%%%
source := { document := "paper-v5", spans := #[{ page := "12", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Spectral gap after removal of constants", text := some { path := "source/arxiv-v5/01-introduction.tex", startLine := 120, endLine := 128 } }, { citation := "Source convention or proof step — Spectral gap after removal of constants", text := some { path := "source/arxiv-v5/14d-critical-eigenvalues.tex", startLine := 58, endLine := 59 } }] }
%%%

*Spectral gap after removal of constants.*

For an actual finite-area cusped surface let $`\Delta_X` denote the nonnegative self-adjoint Laplace–Beltrami operator and let $`\mathbf1^\perp\subset L^2(X,dA)` be the orthogonal complement of constants. Put

$$`G(X)=\inf\operatorname{spec}(\Delta_X|_{\mathbf1^\perp}).`

For the paper's cusped surfaces, use $`G(X)=1/4` when no positive eigenvalue lies below $`1/4`. The gap includes residual eigenvalues; it is not the first cuspidal eigenvalue. The definition does not extend the $`1/4` convention to a closed surface without an additional statement.

*Formalization boundary.* The original register links the definition to the listed declarations. Applications must identify the realization and its normalization. The initial proof depended on unproved inputs. True spectral infimum of the actual closed operator part on constants-perp. It is not capped by definition. The independent finite-area noncompact theorem yields the paper one-quarter convention and equality with the PDE eigenvalue infimum. Same actual Gamma, area, hC; actual IsFiniteMeasure area. The convention theorem additionally assumes noncompactness, excluding closed surfaces. Remaining joint obligation: Same actual Gamma/area in the WP law and measurability of spectral gap over moduli.
:::

:::proof "v5:def:spectral-gap" (uses := "v5:ext:finite-area-laplacian")

This fixes the original mathematical objects and conventions. Constructing their Lean realization is a separate obligation; an abstract interface is not that construction.

:::

:::definition "v5:def:wp-random-surface" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.External.wpProbability, WP.External.V5.wp_probability_of_stable_cusped") (uses := "v5:def:wp-volume")
%%%
source := { document := "paper-v5", spans := #[{ page := "12", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Normalized WP probability law on actual cusped surfaces", text := some { path := "source/arxiv-v5/01-introduction.tex", startLine := 120, endLine := 128 } }, { citation := "Source convention or proof step — Normalized WP probability law on actual cusped surfaces", text := some { path := "source/arxiv-v5/01-introduction.tex", startLine := 3, endLine := 18 } }] }
%%%

*Normalized WP probability law on actual cusped surfaces.*

For a stable type with $`n\ge1`, normalize the orbifold WP measure on $`\mathcal M_{g,n}(\mathbf0)` by its total mass:

$$`\mathbb P^{\mathrm{WP}}_{g,n}(A)=\frac{\operatorname{Vol}_{\mathrm{WP}}(A)}{V_{g,n}}.`

A WP random surface $`X` has this law on the actual moduli space with labelled cusps. Its expectation is $`\mathbb E^{\mathrm{WP}}_{g,n}`. The total mass is finite and strictly positive by the separately registered classical input. Specifying an arbitrary probability law carrying formal length variables does not identify it with this law.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The exact abstract classical cohomology/WP realization and its same-family orbifold measure remain explicit data; no concrete moduli construction or actual symplectic realization is asserted.
:::

:::proof "v5:def:wp-random-surface" (uses := "v5:ext:wp-positive-finite-cusped")

This fixes the original mathematical objects and conventions. Constructing their Lean realization is a separate obligation; an abstract interface is not that construction.

:::

:::definition "v5:def:point-process" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.Probability.pointMeasure_borel_eq_evaluation, WP.Probability.pointMeasure_hasAtomicCountingRepresentation, WP.Probability.RandomPointProcess, WP.Probability.RandomPointProcess.law, WP.Probability.HasAtomicCountingRepresentation, WP.Probability.pointMeasureEvaluationMeasurableSpace")
%%%
source := { document := "paper-v5", spans := #[{ page := "12", pdf := some { path := "source/paper-v5.pdf" }, citation := "Standard convention expanded from notation — Locally finite Radon counting measures and random point processes", text := some { path := "source/arxiv-v5/01-introduction.tex", startLine := 123, endLine := 128 } }, { citation := "Standard convention expanded from notation — Locally finite Radon counting measures and random point processes", text := some { path := "source/arxiv-v5/01-introduction.tex", startLine := 184, endLine := 186 } }, { citation := "Standard convention expanded from notation — Locally finite Radon counting measures and random point processes", text := some { path := "source/arxiv-v5/14a-short-curves.tex", startLine := 27, endLine := 43 } }, { citation := "Standard convention expanded from notation — Locally finite Radon counting measures and random point processes", text := some { path := "source/arxiv-v5/appW-reader-guide.tex", startLine := 94, endLine := 100 } }, { citation := "Standard convention expanded from notation — Locally finite Radon counting measures and random point processes", text := some { path := "source/arxiv-v5/14d-critical-eigenvalues.tex", startLine := 64, endLine := 72 } }] }
%%%

*Standard convention expanded from notation — Locally finite Radon counting measures and random point processes.*

Fix a locally compact, second-countable Hausdorff space $`E` with its Borel σ-algebra. Write $`\mathcal N(E)` for its locally finite Radon counting measures: nonnegative regular Borel measures $`\xi` finite on compact sets and integer-valued on relatively compact Borel sets. Equivalently in this setting, $`\xi=\sum_i m_i\delta_{x_i}` with a countable locally finite set of distinct locations and positive finite integer multiplicities $`m_i`; the empty configuration is allowed. A random point process is a measurable random measure taking values in $`\mathcal N(E)` on a probability space; the standard evaluation σ-algebra is generated by the maps $`\xi\mapsto\xi(B)` for relatively compact Borel windows $`B`.

Multiplicities are retained; simplicity is an additional property. In the paper’s spectral application $`E=[0,1/4)` with its subspace topology and $`\Xi_X=\sum_{0<\lambda_j(X)<1/4}\delta_{\lambda_j(X)}` counts every positive discrete eigenvalue, including residual ones, with multiplicity. Zero is excluded from this SUM while remaining in the ambient state space, so compact tests may meet zero. The paper uses $`[0,\infty)` for rescaled lengths and a product with a discrete type space for marked lengths; each theorem fixes its own ambient $`E`.

*Parameters and scope.* E is lcsc Hausdorff and carries borel E; ξ is deterministic in N(E), and Ξ:Ω→N(E) is measurable on a genuine probability space. Compact subsets of \[0,1/4) stay below 1/4 and may contain 0. A locally finite configuration may have infinite total mass if E is noncompact.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The vague Borel sigma algebra equals the evaluation sigma algebra. Every genuine locally finite Radon counting measure has its countable compact-locally-finite positive integer atomic representation. The two former admissions now have standard-axiom proofs.

*Literature.* [Kallenberg — Random Measures, Theory and Applications — Standard random-measure/Poisson/vague conventions; the paper explicitly cites Chapter 4 for its convergence criterion at appG-critical-proofs.tex:298–303. No specific definition or theorem number is asserted here. — Publisher bibliographic information and chapter titles were checked. The exact textbook definition/criterion text and theorem numbering have not been independently read; the standard definitions here are stated in full, and no theorem is imported merely from the bibliography.](https://link.springer.com/book/10.1007/978-3-319-41598-7)
:::

:::proof "v5:def:point-process"

Definition/notation expansion only. The paper expressly calls its processes random locally finite counting measures and fixes spectral multiplicities. The lcsc/Radon/measurability conventions are made explicit here. Atomic representation, equality of evaluation and vague-Borel σ-algebras, and construction/measurability of the actual spectral or geometric process are separate facts if needed.

:::

:::definition "v5:def:vague-convergence" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.Probability.LocallyFiniteSignedRadonMeasure.pairing_eq_iff_relCompact_values, WP.Probability.LocallyFiniteSignedRadonMeasure.vague_probability_uniform_iff_tests, WP.Probability.LocallyFiniteRadonMeasure.vague_probability_uniform_iff_tests, WP.Probability.LocallyFiniteRadonMeasure.vague_probability_constant_uniform_iff_tests, WP.Probability.LocallyFiniteRadonMeasure.vague_probability_constant_tests_iff_metric, WP.Probability.LocallyFiniteRadonMeasure.vague_probability_tests_iff_metric, WP.Probability.LocallyFiniteSignedRadonMeasure.vague_probability_tests_iff_metric, WP.Probability.LocallyFiniteRadonMeasure.vague_separableSpace, WP.Probability.LocallyFiniteRadonMeasure.VagueConverges, WP.Probability.LocallyFiniteRadonMeasure.VagueAlmostSurely, WP.Probability.LocallyFiniteRadonMeasure.VagueLawConverges, WP.Probability.LocallyFiniteRadonMeasure.VagueInProbabilityUniform, WP.Probability.LocallyFiniteRadonMeasure.VagueInProbabilityByTests, WP.Probability.LocallyFiniteRadonMeasure.VagueInProbabilityToConstantUniform, WP.Probability.LocallyFiniteRadonMeasure.VagueInProbabilityToConstantByTests, WP.Probability.LocallyFiniteRadonMeasure.CompatibleVagueMetric, WP.Probability.LocallyFiniteSignedRadonMeasure.instVagueTopology, WP.Probability.LocallyFiniteSignedRadonMeasure.VagueConverges, WP.Probability.LocallyFiniteSignedRadonMeasure.VagueAlmostSurely, WP.Probability.LocallyFiniteSignedRadonMeasure.VagueLawConverges, WP.Probability.LocallyFiniteSignedRadonMeasure.VagueInProbabilityUniform, WP.Probability.LocallyFiniteSignedRadonMeasure.VagueInProbabilityByTests, WP.Probability.LocallyFiniteSignedRadonMeasure.CompatibleVagueMetric, WP.Probability.LocallyFiniteRadonMeasure, WP.Probability.LocallyFiniteRadonMeasure.ofPointMeasure, WP.Probability.LocallyFiniteRadonMeasure.scale, WP.Probability.RadonDifferencePair, WP.Probability.radonDifferenceSetoid, WP.Probability.LocallyFiniteSignedRadonMeasure, WP.Probability.LocallyFiniteSignedRadonMeasure.pairing, WP.Probability.PointMeasureVagueInProbability") (uses := "v5:def:point-process")
%%%
source := { document := "paper-v5", spans := #[{ page := "13", pdf := some { path := "source/paper-v5.pdf" }, citation := "Standard convention expanded from notation — Vague topology and its deterministic, distributional and probability convergence modes", text := some { path := "source/arxiv-v5/01-introduction.tex", startLine := 198, endLine := 208 } }, { citation := "Standard convention expanded from notation — Vague topology and its deterministic, distributional and probability convergence modes", text := some { path := "source/arxiv-v5/14a-short-curves.tex", startLine := 33, endLine := 43 } }, { citation := "Standard convention expanded from notation — Vague topology and its deterministic, distributional and probability convergence modes", text := some { path := "source/arxiv-v5/14-spectral-guide.tex", startLine := 44, endLine := 54 } }, { citation := "Standard convention expanded from notation — Vague topology and its deterministic, distributional and probability convergence modes", text := some { path := "source/arxiv-v5/14i-fixed-energy-spectrum.tex", startLine := 36, endLine := 46 } }, { citation := "Standard convention expanded from notation — Vague topology and its deterministic, distributional and probability convergence modes", text := some { path := "source/arxiv-v5/appG-critical-proofs.tex", startLine := 293, endLine := 303 } }] }
%%%

*Standard convention expanded from notation — Vague topology and its deterministic, distributional and probability convergence modes.*

For a locally compact, second-countable Hausdorff $`E`, let $`\mathcal M_{\rm Rad}(E)` be the nonnegative Radon measures. Its vague topology is the initial topology of ALL compactly supported continuous real tests $`\varphi\in C_c(E,\mathbb R)`: $`\mu_\alpha\to\mu` vaguely means $$`\int_E\varphi\,d\mu_\alpha\longrightarrow\int_E\varphi\,d\mu\quad\text{for every }\varphi\in C_c(E,\mathbb R).` Point measures carry the restricted topology; normalized counting measures are treated in $`\mathcal M_{\rm Rad}(E)` because multiplying by a noninteger normalization need not preserve integer counts.

For measurable random measures $`\Xi_n,\Xi` with the vague Borel structure, convergence IN DISTRIBUTION for the vague topology is weak convergence of their laws on that topological space: $$`\mathbb E F(\Xi_n)\to\mathbb E F(\Xi)\quad\text{for every bounded continuous }F:\mathcal M_{\rm Rad}(E)\to\mathbb R.` The source probability spaces may vary with n. Vague convergence IN PROBABILITY on a common probability space means $`\mathbb P\{d_v(\Xi_n,\Xi)>\varepsilon\}\to0` for each $`\varepsilon>0`, where $`d_v` is any compatible metric for the vague topology. For a deterministic limit μ, each Ξ\_n may instead live on its own probability space and the same condition uses $`d_v(\Xi_n,\mu)` under its own law. Almost-sure vague convergence means ordinary vague convergence along almost every sample path.

Vague convergence of the expectation measures, when locally finite, means applying the deterministic definition to $`\mathbb E\Xi_n`; this is distinct from weak convergence of the probability LAWS of Ξ\_n. Signed Radon measures with locally finite total variation use the analogous $`C_c`-integral convention where signed spectral measures are explicitly called for. Joint convergence of window counts is a convergence CRITERION to be justified under its hypotheses, rather than the definition of the vague topology. In particular, mean/L1 compact-test estimates in fixed spectral windows and Poisson random-law limits retain their respective stated convergence modes.

*Parameters and scope.* E lcsc Hausdorff, μ\_α,μ Radon; Ξ\_n,Ξ measurable random measures under probability measures. d\_v is a metric compatible with the standard vague topology (available in the lcsc setting); ε>0. Point processes may have varying source spaces for law convergence. Signed-measure applications need their own signed Radon state-space realization.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The true locally finite positive and signed Radon measures use the topology induced by every compactly supported continuous test. The deterministic and almost-sure modes, distributional mode, coordinate probability mode and every compatible metric agree in the stated settings. Finite atomic measures give positive separability and continuous subtraction gives signed separability. All seven original admissions in the signed vague probability module are removed.

*Literature.* [Kallenberg — Random Measures, Theory and Applications — Standard random-measure/Poisson/vague conventions; the paper explicitly cites Chapter 4 for its convergence criterion at appG-critical-proofs.tex:298–303. No specific definition or theorem number is asserted here. — Publisher bibliographic information and chapter titles were checked. The exact textbook definition/criterion text and theorem numbering have not been independently read; the standard definitions here are stated in full, and no theorem is imported merely from the bibliography.](https://link.springer.com/book/10.1007/978-3-319-41598-7)
:::

:::proof "v5:def:vague-convergence"

Convention expansion only. The source explicitly distinguishes vague-in-law Poisson limits, vague-in-probability deterministic density limits, and vague convergence of mean measures. The standard topology and probability-law formulation are expanded here; no count-convergence theorem is asserted as a definition and no actual spectral limit is proved.

:::
