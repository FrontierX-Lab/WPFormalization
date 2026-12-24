import Papers.WP.Proof.Spectral.ActualJointSmoothTransfer
import Papers.WP.Proof.Spectral.ActualJointIsolationWindow
import Papers.WP.Proof.Spectral.ActualJointCuspInjection
import Papers.WP.Proof.Spectral.ActualJointMovingLimit
import Papers.WP.Proof.Spectral.ActualJointModelCounts
import Papers.WP.Proof.Spectral.ActualJointMeanEstimates
import Papers.WP.Proof.Spectral.ActualJointCriticalSpectrum
import Papers.WP.Proof.Spectral.ActualJointFunnelContours
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalAtSupportActual
import Papers.WP.Proof.Spectral.ModelSpectrum.JointFunnelModelSpectrum
import Papers.WP.Proof.Statements
import Papers.WP.Proof.Spectral.Huang.Classical.HuangOriginalExpansion
import Papers.WP.Proof.Spectral.Huang.IntegratedCarrierSplit
import Papers.WP.Proof.Spectral.Huang.IntegratedPatternCutoff
import Papers.WP.Proof.Spectral.Huang.ShortIntegralCusp
import Papers.WP.Proof.Critical.ActualNonsimpleSupport.WholeCarrier
import Papers.WP.Proof.Critical.ActualNonsimpleSupport.WholeCarrierSlots
import Papers.WP.Proof.Critical.ActualNonsimpleSupport.WholeCarrierTypes
import Papers.WP.Proof.Critical.ActualPantsNeighborhoods.Whole
import Papers.WP.Proof.Critical.ModelCountUI.SmallWaist
import Papers.WP.Proof.Critical.ModelCountUI.Whole
import Papers.WP.Proof.Critical.PantsEnergy.Intensity
import Papers.WP.Proof.Critical.PantsEnergy.Whole
import Papers.WP.Proof.Critical.PantsTrimming.Trimming
import Papers.WP.Proof.Critical.PantsUI.EnergyMean
import Papers.WP.Proof.Critical.PantsUI.Moments
import Papers.WP.Proof.Critical.PantsUI.Tails
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeExteriorArc
import Papers.WP.Proof.Probability.LowEnergyFinitePPP.JointLaw
import Papers.WP.Proof.Spectral.CriticalDeepCheck
import Papers.WP.Proof.Spectral.CriticalMatching.ActualEtaMatching.Source
import Papers.WP.Proof.Spectral.CriticalMatching.CriticalExceptional.ActualSource
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.AnnularOrthogonality
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.UnitAnnularObservation
import Papers.WP.Proof.Spectral.CriticalMatching.GapPhaseDiagram
import Papers.WP.Proof.Spectral.CriticalMatching.GoodPantsLowerCount.EnergyWindow
import Papers.WP.Proof.Spectral.CriticalMatching.HuangPrefixCDF.SourceCDF
import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.ObservationInjection
import Papers.WP.Proof.Spectral.CriticalMatching.LocalizedLowerCount.EnergyCount
import Papers.WP.Proof.Spectral.CriticalMatching.LocalizedLowerCount.LiteralProbability
import Papers.WP.Proof.Spectral.CriticalMatching.LocalizedLowerCount.NativeCounts
import Papers.WP.Proof.Spectral.CriticalMatching.LocalizedLowerCount.SpectralCount
import Papers.WP.Proof.Spectral.CriticalMatching.LocalizedLowerCount.Whole
import Papers.WP.Proof.Spectral.CriticalMatching.PositiveCuspZeroDensity.PrefixMean
import Papers.WP.Proof.Spectral.CriticalMatching.SharpCountMatching.ActualMatching
import Papers.WP.Proof.Spectral.CriticalMatching.UniformCuspidalExclusion.Source
import Papers.WP.Proof.Spectral.Cusps.ActualShenWuGapProbability
import Papers.WP.Proof.Spectral.Funnel.Energy.CriticalConstantProjection
import Papers.WP.Proof.Spectral.Funnel.LongWaist
import Papers.WP.Proof.Spectral.Funnel.NativeActualCore.NativeTwoCuspActualCore
import Papers.WP.Proof.Spectral.Funnel.NativeCoreRouting.SourceNative
import Papers.WP.Proof.Spectral.Funnel.NativeOrbitalAssembly.Complete
import Papers.WP.Proof.Spectral.Funnel.NativeOrbitalAssembly.Pointwise
import Papers.WP.Proof.Spectral.Funnel.NativeOrbitalAssembly.SourceFull
import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.NativePantsTopology
import Papers.WP.Proof.Spectral.Funnel.OrientedOrbital.Complete
import Papers.WP.Proof.Spectral.Funnel.OrientedOrbital.NativeFinite
import Papers.WP.Proof.Spectral.Funnel.WordDefinitions
import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.ActualHeckeFactors
import Papers.WP.Proof.Spectral.Funnel.ZetaIntegralSplit.LiteralClosedSplit
import Papers.WP.Proof.Spectral.Hecke.Poincare.SurfaceSeriesComparison
import Papers.WP.Proof.Spectral.Huang.ActualEta.Identification
import Papers.WP.Proof.Spectral.Huang.ActualEta.LiteralIdentification
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.IdentitySpectrumNorm
import Papers.WP.Proof.Spectral.Huang.Adapters.ProvedRawTail
import Papers.WP.Proof.Spectral.Huang.AmbientSource.ActualHuangPolynomial
import Papers.WP.Proof.Spectral.Huang.AmbientSource.ActualIndexedBorelDiagonal
import Papers.WP.Proof.Spectral.Huang.AmbientSource.ActualRetainedEigenspaceTrace
import Papers.WP.Proof.Spectral.Huang.AmbientSource.CutoffOperator
import Papers.WP.Proof.Spectral.Huang.AmbientSource.OriginalPolynomialTraceToolkit
import Papers.WP.Proof.Spectral.Huang.AmbientSource.ResolventScalar
import Papers.WP.Proof.Spectral.Huang.Critical.ActualSharpEnvelopeMoment
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalBoundaryTails
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalComplementaryTail
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalPolynomialErrorLimit
import Papers.WP.Proof.Spectral.Huang.Critical.OriginalSeparatingTails
import Papers.WP.Proof.Spectral.Huang.Critical.OriginalUnabsorbedTails
import Papers.WP.Proof.Spectral.Huang.CriticalKernel.CriticalKernelComplete
import Papers.WP.Proof.Spectral.Huang.Detector.ActualTruncatedTrace
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Complete
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Continuous
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Count
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.OriginalCriticalMonomial
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Polynomial
import Papers.WP.Proof.Spectral.Huang.ModelCauchy.Literal
import Papers.WP.Proof.Spectral.Huang.ModelDistribution.LiteralContour
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangBoundaryObjects
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangOrbital
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangPolynomialNorm
import Papers.WP.Proof.Spectral.Huang.Polynomial.OriginalFourierPolynomial
import Papers.WP.Proof.Spectral.Huang.Polynomial.OriginalOrbitalDefinition
import Papers.WP.Proof.Spectral.Huang.Raw.RecordCount
import Papers.WP.Proof.Spectral.Huang.RawUpper.HuangCarrierTails
import Papers.WP.Proof.Spectral.Huang.RawUpper.SeparatingTailDefinitions
import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalCarrierGeometry
import Papers.WP.Proof.Spectral.Huang.Records.RecordIdentities
import Papers.WP.Proof.Spectral.Huang.Scalar.RawNearSeries
import Papers.WP.Proof.Spectral.Huang.Sublinear.OriginalRetainedRecords
import Papers.WP.Proof.Spectral.HuangMultiplierDefinitions
import Papers.WP.Proof.Spectral.ModelSpectrum.CriticalActualGap
import Papers.WP.Proof.Spectral.ModelSpectrum.FunnelModelComplete
import Papers.WP.Proof.Spectral.ModelSpectrum.OriginalFunnelModelSpectrum
import Papers.WP.Proof.Spectral.Scalar.CriticalDeepChain
import Papers.WP.Proof.Spectral.Scalar.CriticalTailDomain
import Papers.WP.Proof.Spectral.Targets.HeckeModelIntensity
import Papers.WP.Proof.Spectral.V5HeckeStatements
import Papers.WP.Proof.Spectral.V5MultiplierStatements
import Papers.WP.Proof.Spectral.V5NumericalStatements
import Papers.WP.Proof.Spectral.V5StatementComplements
import Papers.WP.Proof.Spectral.WeilPetersson.CriticalConditionalWrapper
import Papers.WP.Proof.Spectral.WeilPetersson.LiteralCriticalExceptional
import Papers.WP.Proof.Spectral.WeilPetersson.LiteralCriticalOrdered
import Papers.WP.Proof.Spectral.WeilPetersson.LiteralCriticalOrthogonal
import Papers.WP.Proof.Spectral.WeilPetersson.LiteralCriticalResidualRanks
import Verso
import VersoManual
import VersoBlueprint

/-! Generated v5 mathematical Blueprint chapter; see audit/v5/targets.json. -/

open Verso.Genre Verso.Genre.Manual Informal

set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.style.emptyLine false

#doc (Manual) "v5: Critical spectral laws and positive traces" =>

# v5: Critical spectral laws and positive traces

Source: paper v5. Informal statements and proof outlines below do not constitute checked Lean proofs.

:::lemma_ "v5:claim:funnel-model-spectrum" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.FunnelSpectrumComplete.original_literal_funnel_exponent_and_bottom, WP.V5.Spectral.FunnelSpectrumComplete.original_literal_funnel_exponent_and_ground, WP.V5.Spectral.FunnelSpectrumComplete.source_all_funnel_model_spectrum, WP.V5.Spectral.FunnelSpectrumComplete.actual_all_funnel_model_spectrum")
%%%
source := { document := "paper-v5", spans := #[{ page := "78", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Unique positive funnel ground state and continuity", text := some { path := "source/arxiv-v5/14d-critical-eigenvalues.tex", startLine := 25, endLine := 46 } }] }
%%%

*Unnumbered — Unique positive funnel ground state and continuity.*

Let $`F_s` be the complete hyperbolic surface with two cusps and one funnel
whose convex core is $`P_s`, with boundary length $`s>0`; we call $`F_s`
the funnel model of waist $`s`. Write $`\beta(s)`
for its lowest eigenvalue; see \[Borthwick\] for the spectral theory
of surfaces with funnels. The relation between the bottom of the spectrum
and the critical exponent goes back to Patterson \[Patterson\]. The
cusp theorem of Beardon \[Beardon\]
and the spectral relation of Sullivan \[Sullivan, Theorems 2.17 and 2.21\]
give
$$`
 \beta(s)=\delta(s)(1-\delta(s))\in(0,1/4),
 \qquad 1/2<\delta(s)<1,
`
where $`\delta(s)` is the critical exponent of its uniformizing group.
By \[BMM, Theorem 1.5 and Corollary 1.6\], there is at most one
eigenvalue below $`1/4`, counted with multiplicity; since $`\delta(s)>1/2`,
there is exactly one.
The function $`\beta` is continuous, including the limit $`\beta(s)\to0`
as $`s\downarrow0`, by spectral continuity through pinching
\[Schulze, Theorems 2.14 and 3.21\]; the pinched finite-area
component is the thrice-punctured sphere, whose constant eigenfunction

*Parameters and scope.* For every s>0 exactly one L2 eigenvalue below1/4, simple, beta=delta(1-delta) in(0,1/4);1/2<delta<1; beta continuous and beta(s)->0 as s down0.

*Formalization boundary.* For the literal two-cusp funnel family the Laplacian has bottom δ(1−δ) of multiplicity one, with no other eigenvalue below one quarter. The energy extends continuously to zero and tends to one quarter at infinity.
:::

:::proof "v5:claim:funnel-model-spectrum" (uses := "v5:ext:bmm-small-spectrum, v5:ext:patterson-sullivan-cusp, v5:ext:schulze-spectral-continuity")

Apply cusp critical-exponent/spectral relation, BMM with Euler characteristic -1, and Schulze spectral continuity at the one-funnel pinching family.

:::

:::definition "v5:def:funnel-model" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Task2.CriticalMoving.Next.actualFunnelGroup, WP.V5.Task2.CriticalMoving.Next.actualFunnelEnergy, WP.V5.Spectral.NativePantsTopologyProof.native_two_cusp_hasPantsTopology, WP.V5.Spectral.NativeActualCoreProof.native_two_cusp_actual_core, WP.V5.Spectral.NativeCoreRouting.source_native_two_cusp_core_route, WP.V5.Spectral.HeckePoincareProof.actual_waist_surface_exponent")
%%%
source := { document := "paper-v5", spans := #[{ page := "78", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Two-cusp one-funnel model and its bottom eigenvalue", text := some { path := "source/arxiv-v5/14d-critical-eigenvalues.tex", startLine := 25, endLine := 46 } }] }
%%%

*Unnumbered — Two-cusp one-funnel model and its bottom eigenvalue.*

For every $`s>0`, let $`P_s` be the hyperbolic pair of pants with two cusps and a geodesic boundary of length $`s`. Let $`F_s` be its complete extension by an infinite hyperbolic funnel. Write $`\beta(s)` for the bottom of its Laplace spectrum and $`\delta(s)` for its uniformizing group critical exponent. Positivity, uniqueness, and continuity are separate results.

*Parameters and scope.* For every real waist s>0. P\_s is a hyperbolic pair of pants with two cusps and one geodesic boundary of length s; F\_s is its complete funnel extension; beta(s) is the bottom eigenvalue; delta(s) is the critical exponent. The assertions about existence, uniqueness and continuity below are separate results.

*Formalization boundary.* The original register links the definition to the listed declarations. Applications must identify the realization and its normalization. The initial proof depended on unproved inputs. For every positive physical waist, the model is the SAME literal two-parabolic real-SL complete quotient. The native positive-boundary source is identified with its actual closed convex core by an isometry preserving the complete physical area; the complete closed boundary and primitive catalogue are transported, and the core has the actual genus-zero/two-cusp/one-boundary pants topology. The actual operator bottom and the actual Poincare convergence exponent are defined on that same model. Normal D/M/N/F compatibility remains explicit; this definition does not assert eta identification, WP statistics or any new limit law. The full spectral conjunction remains a separate source target.
:::

:::proof "v5:def:funnel-model"

Definition/notation only;embedded existence or spectral identities are separately recorded as result inputs.

:::

:::definition "v5:def:critical-energy-intensity" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Task2.CriticalMoving.Next.energyIntensity, WP.V5.Task2.CriticalMoving.Next.waistIntensity, WP.V5.Task2.CriticalMoving.Next.waistToEnergy, WP.V5.Task2.CriticalMoving.Next.modelEnergy, WP.V5.Stage1.GoodPantsLowerCount.modelEnergy_range, WP.V5.Stage1.PantsEnergy.original_energyIntensity_finiteOnCompacts, WP.V5.Stage1.PantsEnergy.original_energyIntensity_nullSingleton, WP.V5.Stage1.CriticalActualGap.firstGap_actual_measure") (uses := "v5:def:funnel-model")
%%%
source := { document := "paper-v5", spans := #[{ page := "78", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Critical pushforward energy intensity", text := some { path := "source/arxiv-v5/14d-critical-eigenvalues.tex", startLine := 50, endLine := 59 } }] }
%%%

*Unnumbered — Critical pushforward energy intensity.*

Retain the pants process $`\mathcal Q_c` and its intensity $`\mu_c` from
(source eq:cluster-intensities), and define the energy intensity
$$`
 \nu_c(B)=\frac{c^2}{8\pi^2}\int_0^\infty
       \mathbf1_{\{\beta(s)\in B\}}\sinh(s/2)\,ds,
 \qquad B\subset[0,1/4).
`
It is finite on compact subsets of $`[0,1/4)` and has no atom at zero.
We use $`G(X)=\inf\operatorname{spec}(\Delta_X|\mathbf1^\perp)` for the
gap, with $`G(X)=1/4` when no positive eigenvalue lies below $`1/4`.

*Parameters and scope.* For every fixed c>0 and Borel B subset \[0,1/4); integral in the positive waist s with density c^2 sinh(s/2)/(8pi^2). The gap convention agrees with v5:def:spectral-gap.

*Formalization boundary.* The original register links the definition to the listed declarations. Applications must identify the realization and its normalization. The initial proof depended on unproved inputs. The fixed original model energy has a proved positive-subquarter range. The actual intensity is the literal positive-waist pushforward with density c^2\*sinh(s/2)/(8\*pi^2), is finite on every compact low-energy set and has no atom at zero (indeed it has no atoms). The intensity is not assigned as a free measure or statistical field. The original spectral gap is the true operator infimum; its quarter-fallback/first-gap identification is used ONLY for finite-area NONCOMPACT source quotients and is not imposed on closed surfaces. The computed pushedWaistIntensity comparison remains INFO-only and is excluded from the public statement selection.
:::

:::proof "v5:def:critical-energy-intensity"

Definition/notation only;embedded existence or spectral identities are separately recorded as result inputs.

:::

:::theorem "v5:thm:critical-eigenvalues" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.CriticalExceptionalActual.source_actual_critical_orthogonal_spectrum, WP.V5.Task2.CriticalMoving.Wrappers.literal_critical_orthogonal_spectrum, WP.V5.Task2.CriticalMoving.Wrappers.literal_critical_exceptional_spectrum, WP.V5.Task2.CriticalMoving.Wrappers.criticalExceptionalSpectrum, WP.V5.Task2.CriticalMoving.Wrappers.joint_literal_critical_orthogonal_spectrum") (uses := "v5:def:critical-energy-intensity, v5:def:funnel-model, v5:def:low-spectrum, v5:def:poisson-process, v5:def:spectral-gap, v5:def:vague-convergence, v5:def:wp-random-surface")
%%%
source := { document := "paper-v5", spans := #[{ page := "78", pdf := some { path := "source/paper-v5.pdf" }, anchor := "thm:critical-eigenvalues", citation := "15.1 — Critical exceptional spectrum", text := some { path := "source/arxiv-v5/14d-critical-eigenvalues.tex", startLine := 61, endLine := 92 } }, { citation := "15.1 — Critical exceptional spectrum", text := some { path := "source/arxiv-v5/14f-critical-localization.tex", startLine := 108, endLine := 277 } }] }
%%%

*15.1 — Critical exceptional spectrum.*

Suppose $`g\to\infty` and $`n/\sqrt g\to c\in(0,\infty)`. For a
Weil--Petersson random surface $`X\in\mathcal M_{g,n}`,
$$`
 \Xi_X:=\sum_{0<\lambda_j(X)<1/4}\delta_{\lambda_j(X)}
 \ \Longrightarrow\
 \Xi_c:=\sum_{s\in\mathcal Q_c}\delta_{\beta(s)}
`
in the vague topology on $`[0,1/4)`. All discrete eigenvalues, including
residual eigenvalues, are counted with multiplicity. The limit is a
Poisson random measure of intensity $`\nu_c`, and
$`\mathbb E\Xi_X\to\nu_c` vaguely. In particular $`G(X)` converges in
distribution to $`G_c\in(0,1/4)` with
$$`
 \mathbb P\{G_c>t\}=\exp\{-\nu_c([0,t])\},\qquad 0\le t<1/4.
`
Writing $`\Xi_X^{\rm res}` and $`\Xi_X^{\rm cusp}` for the residual and
cuspidal parts, respectively, we have jointly
$$`
 (\Xi_X^{\rm res},\Xi_X^{\rm cusp})
       \Longrightarrow(\Xi_c,0),\qquad
 \mathbb E\Xi_X^{\rm res}\longrightarrow\nu_c,
 \quad\mathbb E\Xi_X^{\rm cusp}\longrightarrow0
`
in the same vague topologies. More generally, let $`C_\varepsilon(X)`
be the cuspidal multiplicity in $`(0,1/4-\varepsilon]`. For every fixed
$`0<M<\infty` and $`0<\varepsilon<1/4`,
$$`
 \sup_{1\le n\le M\sqrt g}
       \mathbb E^{\rm WP}_{g,n}C_\varepsilon(X)\longrightarrow0.
`

*Parameters and scope.* g->infty,n/sqrt(g)->fixed c in(0,infty); normalized WP law; vague topology on \[0,1/4), all positive discrete multiplicities including residual. Uniform cuspidal assertion quantifies every fixed M and epsilon in(0,1/4).

*Formalization boundary.* The actual orthogonal decomposition gives the joined limit, including total and split point processes, vague means, gap law and uniform cuspidal exclusion. The measurable energy coordinate agrees with the original funnel energy at every positive waist.
:::

:::proof "v5:thm:critical-eigenvalues" (uses := "v5:claim:critical-count-matching, v5:claim:critical-residual-exhaustion, v5:ext:poisson-mapping-void, v5:lem:critical-skeleton")

Use mean trace and funnel identification, deep disjoint neighborhoods and local minmax; exhaust limiting means to obtain L1 count matching. Pushforward/void probabilities give process,gap,order statistics. Quantitative cusp observations plus matching dimension make actual low spaces residual. For uniform envelope cuspidal exclusion pass to a finite limiting cusp ratio, using the local count bound at ratio0.

:::

:::lemma_ "v5:lem:funnel-long-waist" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.FunnelLongWaist.paper_long_waist_integrable, WP.V5.Spectral.FunnelLongWaist.actual_funnel_critical_exponent_tendsto, WP.V5.Spectral.FunnelLongWaist.actual_funnel_energy_tendsto, WP.V5.Spectral.FunnelLongWaist.actual_funnel_long_waist") (uses := "v5:def:funnel-model")
%%%
source := { document := "paper-v5", spans := #[{ page := "79", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:funnel-long-waist", citation := "15.2 — Long-waist funnel tail and spectral endpoint", text := some { path := "source/arxiv-v5/14d-critical-eigenvalues.tex", startLine := 136, endLine := 145 } }, { citation := "15.2 — Long-waist funnel tail and spectral endpoint", text := some { path := "source/arxiv-v5/14d-critical-eigenvalues.tex", startLine := 148, endLine := 178 } }] }
%%%

*15.2 — Long-waist funnel tail and spectral endpoint.*

For every $`z>1/2`, sufficiently large $`S` satisfies
$$`
 \int_S^\infty\sinh(s/2)
   \sum_{\gamma\ {\rm primitive\ oriented}}\sum_{k\ge1}
       \ell_\gamma e^{-zk\ell_\gamma}\,ds<\infty.
`
Moreover $`\delta(s)\to1/2` as $`s\to\infty`. Thus for each $`t<1/4`
there is $`S_t<\infty` such that $`\beta(s)>t` for $`s>S_t`.

*Parameters and scope.* Every real z>1/2 admits sufficiently large S (depending on z); sums all primitive oriented classes and repeats; endpoint delta(s)->1/2, hence every fixed t<1/4 admits S\_t.

*Formalization boundary.* The four original results give integrability of the oriented primitive sum on a tail for each exponent above one half, convergence of the exponent and energy, and the eventual strict threshold for every subquarter energy.
:::

:::proof "v5:lem:funnel-long-waist" (uses := "v5:claim:funnel-model-spectrum, v5:eq:funnel-word, v5:ext:bjp-zeta-spectrum")

Two-parabolic word normal form gives length bound; sum over all nonzero exponents to a geometric series with zeta(2z0). Choose1/2<z0<z and large S; absorb length by u exp(-(z-z0)u)<=1/(e(z-z0)). Nonzero Euler product and BJP spectral zero imply delta<=z0.

:::

:::proposition "v5:eq:funnel-word" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.CriticalMoving.alternatingWord, WP.V5.Task2.CriticalMoving.hyperbolicTranslationLength, WP.V5.Task2.CriticalMoving.funnel_word")
%%%
source := { document := "paper-v5", spans := #[{ page := "79", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:funnel-word", citation := "15.8 — Alternating-word length estimate", text := some { path := "source/arxiv-v5/14d-critical-eigenvalues.tex", startLine := 148, endLine := 178 } }] }
%%%

*15.8 — Alternating-word length estimate.*

Use the two-parabolic marking
$$`
 A=\begin{pmatrix}1&a\\0&1\end{pmatrix},\quad
 B=\begin{pmatrix}1&0\\-a&1\end{pmatrix},\quad
 a=2\cosh(s/4)=\kappa+\kappa^{-1},\quad\kappa=e^{s/4}.
`
These generate the free group of $`F_s`, and $`AB` represents the waist.
Every hyperbolic conjugacy class has an alternating cyclic representative
$`W=A^{m_1}B^{n_1}\cdots A^{m_q}B^{n_q}` with nonzero integer exponents.
For $`C(u)=\left(\begin{smallmatrix}u&-1\\1&0\end{smallmatrix}\right)`,
$`A^mB^n=-C(ma)C(na)`. The projective map of $`C(ma)` sends
$`r\in[-\kappa^{-1},\kappa^{-1}]` to $`(ma-r)^{-1}`, where $`r=x_2/x_1` is
the ratio of the coordinates on which $`C(ma)` acts; it preserves this
interval and contracts it by at most $`\kappa^{-2}`. Its first-coordinate
expansion is at least $`|m|\kappa`. At the fixed direction of the product,
the expanding eigenvalue therefore gives
$$`
 \ell(W)\ge qs+2\sum_{j=1}^q\log|m_jn_j|.
`
Consequently, for $`z_0>1/2`, the sum of $`e^{-z_0\ell(W)}` over all
such words is bounded by
$$`
 \sum_{q\ge1}\{4\zeta(2z_0)^2e^{-z_0s}\}^q.
`
This overcounts every oriented conjugacy class, including powers.
Choose $`1/2<z_0<z` and then $`S` so that the ratio is at most $`1/2`.
The inequality $`ue^{-(z-z_0)u}\le[e(z-z_0)]^{-1}` bounds the sum
in (source eq:funnel-tail) by $`C_{z,z_0}e^{-z_0s}`, proving integrability.
The same word estimate makes the Selberg Euler product nonzero in
$`\Re u\ge z_0` for large $`s`. Its eigenvalue zero at $`\delta(s)`
\[BJP, Theorem 1.1\] implies $`\delta(s)\le z_0` there.

*Parameters and scope.* s>0, kappa=exp(s/4), a=kappa+kappa^-1; q>=1 and all m\_i,n\_i nonzero integers.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The exact original q\*s + 2 sum(log|m\_i\*n\_i|) lower bound holds for the actual translation length of the literal alternating parabolic word, with every signed nonzero integer exponent and original parameters. It supplies the complete word inequality component of the long-waist argument, not the entire geometric parent lemma. Common actual geometric/WP source realizations and remaining paper targets remain explicit.
:::

:::proof "v5:eq:funnel-word"

The projective maps preserve \[-kappa^-1,kappa^-1\], contract by kappa^-2, and expand the first coordinate by |m|kappa; use the fixed direction of the cyclic product.

:::

:::definition "v5:def:huang-multiplier" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Task2.CriticalMoving.HuangMultiplier, WP.V5.Task2.CriticalMoving.HuangMultiplier.h, WP.V5.Task2.CriticalMoving.HuangMultiplier.f, WP.V5.Task2.CriticalMoving.HuangMultiplier.imaginaryValue, WP.V5.Task2.CriticalMoving.HuangMultiplier.endpoint, WP.V5.Task2.CriticalMoving.HuangMultiplier.properties, WP.V5.Task2.CriticalReviewFixes.huang_multiplier_exists")
%%%
source := { document := "paper-v5", spans := #[{ page := "80", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Admissible positive multiplier", text := some { path := "source/arxiv-v5/14e-critical-mean.tex", startLine := 16, endLine := 26 } }] }
%%%

*Unnumbered — Admissible positive multiplier.*

of Huang \[HuangGap, Section 1.2\]:
$`h=b_0*b_0` is even, nonnegative, smooth, supported in $`[-L,L]` for a
fixed $`L>0`, and has
integral one, $`f(r)=\int h(u)e^{-iru}\,du`, and $`a=f(i/2)>1`.
Thus $`0\le f(r)\le1` for real $`r`, while $`\tau\mapsto f(i\tau)`
is strictly increasing for $`\tau>0`. The support length $`L` enters
the main text only through the cusp truncation height $`Y_Q=3e^{LQ}` below.
Subsection (source rev:subsec-huang-inputs) of
Appendix (source app:critical-trace) restates in our notation the results
of \[HuangGap\] used in this subsection; in particular
Definition (source rev:def-huang-orbital) introduces the orbital functional

*Parameters and scope.* One fixed even nonnegative smooth h=b0\*b0, integral 1, support in \[-L,L\], fixed L>0; f is its Fourier transform and a=f(i/2)>1. Dependence on this choice is permitted, dependence on g,n,Q is not.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The actual normalized smooth even compact bump constructs the original admissible test. The unchanged original self-convolution and complex Fourier transform now satisfy the complete source properties: smooth/even/nonnegative h, exact imaginary-axis identity, real Fourier reality/positivity/upper bound, strict imaginary monotonicity and endpoint>1. Both original existence and full properties have standard-axiom proofs. The same L and Lebesgue/exponential normalization are retained; this scalar definition supplies no actual-surface trace, WP statistic or geometric limit.
:::

:::proof "v5:def:huang-multiplier"

Definition/notation only;embedded existence or spectral identities are separately recorded as result inputs.

:::

:::proposition "v5:prop:critical-mean" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.NormalSourceMean.exists_actual_source_critical_compact_mean_from_spectral_trace, WP.V5.Spectral.NormalSourceMean.exists_actual_source_critical_mean_of_native_bruin, WP.V5.Spectral.NormalSourceMean.exists_actual_source_critical_compact_mean_of_native_bruin, WP.V5.Spectral.NormalSourceMean.actual_source_critical_mean_with_data, WP.V5.Spectral.NormalSourceMean.exists_actual_source_critical_mean_realization, WP.V5.Spectral.NormalSourceMean.joint_exists_actual_source_critical_compact_mean_from_spectral_trace, WP.V5.Spectral.NormalSourceMean.joint_exists_actual_source_critical_mean_realization") (uses := "v5:def:huang-multiplier, v5:def:low-spectrum, v5:def:wp-random-surface, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "80", pdf := some { path := "source/paper-v5.pdf" }, anchor := "prop:critical-mean", citation := "15.3 — Critical mean spectrum", text := some { path := "source/arxiv-v5/14e-critical-mean.tex", startLine := 59, endLine := 69 } }, { citation := "15.3 — Critical mean spectrum", text := some { path := "source/arxiv-v5/14e-critical-mean.tex", startLine := 71, endLine := 141 } }] }
%%%

*15.3 — Critical mean spectrum.*

If $`n/\sqrt g\to c\in(0,\infty)`, then, for every
$`\psi\in C_c^\infty((1,\infty))`,
$$`
 \mathbb E\sum_{0<\lambda_j<1/4}
 \psi\bigl(f(i\sqrt{1/4-\lambda_j})\bigr)
 \longrightarrow \frac{c^2}{2}\int\psi\,d\eta_2.
`
The tests may be nonzero at $`a`; the constant eigenfunction is excluded
before taking the limit. The assertion includes residual eigenvalues.

*Parameters and scope.* Every n/sqrt(g)->c in(0,infty), every psi in smooth compact tests on(1,infty), tests permitted nonzero at a; zero eigenfunction excluded before limit; residual eigenvalues included.

*Formalization boundary.* The multiplier and compact physical mean limits are obtained on one actual WP family. The exceptional measure is chosen before the critical sequences, and both mean limits use the factor c squared over two.
:::

:::proof "v5:prop:critical-mean" (uses := "v5:claim:critical-envelope-first-moment, v5:claim:critical-local-count, v5:eq:critical-polynomial-error, v5:ext:chebyshev-smooth-approximation, v5:rev:lem-huang-exceptional, v5:rev:lem-huang-retained-mass, v5:rev:lem-huang-trace")

Critical polynomial error, Chebyshev approximation to psi/x, conditional positive trace first moment and exact constant removal yield mean compressed exceptional trace. Finite-order distributions control the quadratic coefficient; n choose2/g->c^2/2. Retained mass and local expected count remove all eigenfunction weights; continuous compact physical tests follow by smooth majorants.

:::

:::proposition "v5:eq:critical-polynomial-error" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.NormalSourceMean.critical_actual_polynomial_trace_norm, WP.V5.Spectral.critical_polynomial_error_tendsto, WP.V5.Spectral.NormalSourceMean.critical_actual_polynomial_trace_fixed_data, WP.V5.Spectral.NormalSourceMean.joint_critical_actual_polynomial_trace_norm")
%%%
source := { document := "paper-v5", spans := #[{ page := "80", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:critical-polynomial-error", citation := "15.11 — Growing-degree critical polynomial orbital estimate", text := some { path := "source/arxiv-v5/14e-critical-mean.tex", startLine := 71, endLine := 88 } }] }
%%%

*15.11 — Growing-degree critical polynomial orbital estimate.*

Choose $`M>c+1`, so $`n+1\le M\sqrt g` eventually.
Appendix (source app:critical-trace) extends Huang's orbital estimate to
this envelope, with constants depending on $`M`. In particular, for
$`Q=\lfloor g^\sigma\rfloor` with sufficiently small $`\sigma>0`, and
$`p=x\widetilde p` of degree at most $`Q`, it gives
$$`
 \left|\mathbb E\mathcal O_X(p)-\omega_1(p)
                   -g^{-1}\omega_{2,n}(p)\right|
 \le\left\{\frac{2(n+1)^3 A_Q^3}{g^2}
       +\frac{(n+1)^2}{g}2^{-Q}\right\}
       \|\widetilde p\|_{[0,a]}=o(1)\|\widetilde p\|_{[0,a]},
`
where $`A_Q=(3C_0Q)^{D_0}` and the coefficients are exactly those of
Lemmas (source rev:lem-huang-coefficients) and (source rev:lem-huang-transfer)
(the coefficients of \[HuangGap, Lemma 6.7\]; the transfer is the
deterministic part of the proof of \[HuangGap, Proposition 6.9\]).
The same appendix

*Parameters and scope.* For fixed M>=1, n+1<=M sqrt(g), Q=floor(g^sigma) with sufficiently small fixed sigma>0, p=x ptilde real, degree<=Q. A\_Q=(3C0 Q)^D0. Constants depend on M and f.

*Formalization boundary.* Uniform trace control on the joint family has a power saving for all degrees in the prescribed range. The original error limit and fixed-data estimate provide the approximation step for the mean.
:::

:::proof "v5:eq:critical-polynomial-error" (uses := "v5:eq:critical-monomial-error, v5:rev:lem-huang-coefficients, v5:rev:lem-huang-transfer")

Apply the new critical monomial remainder, classical deterministic polynomial transfer, and coefficient bound; terminal conversion is <=((n+1)^2/g)2^-Q; 3sigma D0<1/2 yields o(1).

:::

:::proposition "v5:claim:compact-spectrum-smooth-majorant-transfer" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.AmbientSpectral.actual_huang_borel_smooth_removed_diagonal, WP.V5.AmbientSpectral.actual_huang_borel_indexed_exceptional_diagonal, WP.V5.AmbientSpectral.actual_retained_positive_spectral_mass_eq_indexed, WP.V5.AmbientSpectral.actual_retained_positive_eigenspace_mass, WP.V5.Spectral.CriticalMeanProof.joint_compact_spectral_transfer")
%%%
source := { document := "paper-v5", spans := #[{ page := "80", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Deterministic positive-trace approximation and retained-mass removal", text := some { path := "source/arxiv-v5/14e-critical-mean.tex", startLine := 88, endLine := 141 } }] }
%%%

*Deterministic positive-trace approximation and retained-mass removal.*

For $`\psi\in C_c^\infty((1,\infty))`, $`\xi=\psi/x`, $`v_Q=xr_Q` and $`e_Q=\|r_Q-\xi\|_\infty`, positivity gives $`|\tau^\circ_{X,Q}(v_Q)-\tau^\circ_{X,Q}(\psi)|\le e_Q\tau_{X,Q}(x)`. On an energy support contained in $`(0,1/4-\varepsilon]`, removal of retained masses costs at most $`\|\psi\|_\infty e^{-2\sqrt\varepsilon LQ}N_X(1/4-\varepsilon)`. The constant projection is removed first. With the actual expected first-moment and local-count bounds supplied in the application, smooth majorants extend an established smooth-test mean limit to compact continuous physical-energy tests.

*Parameters and scope.* An individual finite-area surface X and an admissible positive multiplier Q>=1, common truncation height Y\_Q=3e^(LQ), approximation e\_Q Fixed epsilon>0 separates the energy support from 1/4; expected/scaled bounds are supplied separately

*Formalization boundary.* For each surface the normalized WP model supplies the positive compression with the constant mode removed. The quotient error and the actual retained-mass error now use exactly the same height as the integrated first moment, and their sum bounds the unweighted statistic. The verified joint local count controls the exponential loss. The joint compact mean theorem already transfers the multiplier limit to all continuous compact physical tests on the same model.
:::

:::proof "v5:claim:compact-spectrum-smooth-majorant-transfer" (uses := "v5:rev:lem-huang-trace, v5:rev:lem:huang-retained-mass")

Apply the source positive-trace inequality and cusp-uniform retained-mass bound. The deterministic inequalities carry no assumption on n/sqrt(g); their scaled expectations must be checked independently in each regime. Do not import the finite-c mean limit.

:::

:::proposition "v5:eq:critical-orbital-identity" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.NativeFullAssembly.source_correction_w2_full_model_orbital, WP.V5.Spectral.NativeFullAssembly.source_native_filling_plus_waist_eq_model, WP.V5.Spectral.NativeFullAssembly.source_native_full_orbital_eq_model, WP.V5.Spectral.OrientedFunnel.physicalOrientedOrbital, WP.V5.Spectral.OrientedFunnel.source_funnel_short_finite, WP.V5.Spectral.OrientedFunnel.source_funnel_full_oriented_dictionary, WP.V5.Spectral.OrientedFunnel.source_weighted_oriented_orbital_integrable, WP.V5.Spectral.OrientedFunnel.source_correction_w2_full_oriented_orbital, WP.V5.Spectral.NativeFullAssembly.joint_source_correction_w2_full_model_orbital, WP.V5.Spectral.OrientedFunnel.joint_source_funnel_full_oriented_dictionary, WP.V5.Spectral.OrientedFunnel.joint_source_weighted_oriented_orbital_integrable, WP.V5.Spectral.OrientedFunnel.joint_source_correction_w2_full_oriented_orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "81", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:critical-orbital-identity", citation := "15.12 — Quadratic orbital coefficient as a funnel integral", text := some { path := "source/arxiv-v5/14e-critical-mean.tex", startLine := 143, endLine := 157 } }] }
%%%

*15.12 — Quadratic orbital coefficient as a funnel integral.*

It remains to identify $`\eta_2`. Put
$`w(s)=\sinh(s/2)/(4\pi^2)`. Huang's explicit quadratic coefficient
\[HuangGap, Section 3.7\] gives the exact identity
$$`
 \Lambda_2(H)=\int_0^\infty w(s)\mathcal O_{F_s}(H)\,ds,
 \qquad
 \mathcal O_{F_s}(H)=\sum_{\gamma\ \mathrm{primitive\ oriented}}
 \sum_{k\ge1}\frac{\ell_\gamma H(k\ell_\gamma)}
                         {2\sinh(k\ell_\gamma/2)}.
`
The sum includes the two oriented waist classes and all nonsimple
classes in the pants. The former give
$`\sum_{k\ge1}sH(ks)/\sinh(ks/2)`, and the latter give Huang's
$`Z_2=(8\pi^2)^{-1}\int 2\sinh(s/2)I_2(s)\,ds`; this verifies the
normalization in (source eq:critical-orbital-identity).

*Parameters and scope.* Every admissible compactly supported orbital test H; w(s)=sinh(s/2)/(4pi^2); all oriented primitives and all repeats.

*Formalization boundary.* The second coefficient equals the integral of the full funnel orbital on the original marked source. Absolute integrability and the oriented repetition dictionary retain both orientations and the physical hyperbolic sine density.
:::

:::proof "v5:eq:critical-orbital-identity" (uses := "v5:ext:huang-canonical-coefficients")

Separate the two oriented simple waist classes and the nonsimple pants classes in Huang Section3.7; their normalizations give the displayed exact integral.

:::

:::definition "v5:def:critical-selberg-regularization" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Spectral.ModelZeta.original_actual_funnel_regularization_factors") (uses := "v5:def:funnel-model")
%%%
source := { document := "paper-v5", spans := #[{ page := "81", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Waist and eigenvalue factors in funnel Selberg zeta", text := some { path := "source/arxiv-v5/14e-critical-mean.tex", startLine := 159, endLine := 170 } }] }
%%%

*Unnumbered — Waist and eigenvalue factors in funnel Selberg zeta.*

The analytic input for the identification is a regularized Selberg
zeta function of $`F_s` that is uniformly controlled through the pinching
limit $`s\downarrow0`. Let $`Z_s(z)` be the Selberg zeta function of $`F_s`
in the oriented primitive-class convention of \[BJP\], that is, the
Euler product used in Lemma (source lem:funnel-long-waist), and set
$$`
 D_s(z)=\prod_{j\ge0}(1-e^{-(z+j)s})^2,\qquad
 N_s(z)=\beta(s)-z(1-z).
`
Thus $`D_s` is the contribution of the two oriented waist classes to the
Euler product, and $`N_s` vanishes exactly at $`z=\delta(s)` and
$`z=1-\delta(s)`.

*Parameters and scope.* s>0, complex z, both oriented primitive waist classes give the square in D\_s; N\_s=beta(s)-z(1-z).

*Formalization boundary.* The original register links the definition to the listed declarations. Applications must identify the realization and its normalization. The initial proof depended on unproved inputs. The actual Hecke pair of pants and its physical waist supply exactly the squared oriented Euler product factor D\_s. The small eigenvalue factor on the same closed operator with actual multiplicity is the printed N\_s; the analytic pinching lemma remains separately registered.
:::

:::proof "v5:def:critical-selberg-regularization"

Definition/notation only;embedded existence or spectral identities are separately recorded as result inputs.

:::

:::lemma_ "v5:rev:lem-schulze-pinching" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.ZetaSplit.literal_closed_funnel_regularized_zeta, WP.V5.Spectral.ZetaSplit.joint_literal_closed_funnel_regularized_zeta") (uses := "v5:def:funnel-model")
%%%
source := { document := "paper-v5", spans := #[{ page := "81", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem-schulze-pinching", citation := "15.4 — Regularized zeta function through pinching", text := some { path := "source/arxiv-v5/14e-critical-mean.tex", startLine := 172, endLine := 182 } }, { citation := "15.4 — Regularized zeta function through pinching", text := some { path := "source/arxiv-v5/14e-critical-mean.tex", startLine := 184, endLine := 237 } }] }
%%%

*15.4 — Regularized zeta function through pinching.*

For every $`s>0` the function $`Z_s/(D_sN_s)` is holomorphic and zero-free
on $`\{\Re z>1/2\}`. For every $`S>0` and every compact
$`K\subset\{\Re z>1/2\}` there are constants
$`0<c_{K,S}\le C_{K,S}<\infty` such that
$$`
 c_{K,S}\le\Bigl|\frac{Z_s(z)}{D_s(z)N_s(z)}\Bigr|\le C_{K,S}
 \qquad(z\in K,\ 0<s\le S).
`

*Parameters and scope.* Every s>0; for every S>0 and compact K in Re z>1/2 there are constants0<c\_K,S<=C\_K,S uniform all0<s<=S,z inK. Oriented zeta convention; cancel both waist orientations and the unique eigenvalue polynomial.

*Formalization boundary.* The regularized quotient is holomorphic and zero free, including the removable spectral point. Uniform compact bounds hold down to the pinched end for the literal family, using the established joint continuity theorem.
:::

:::proof "v5:rev:lem-schulze-pinching" (uses := "v5:claim:funnel-model-spectrum, v5:ext:bjp-zeta-spectrum, v5:ext:schulze-regularized-zeta")

Represent F\_s using Schulze one-vertex three-phantom-edge augmented graph,two zero edges and one length s. Elementary parabolic components have zeta1 and no L2 eigenvalues; pinched limit is thrice-punctured sphere plus3 elementary components. Identify D\_s with its edge regularizer and N\_s with its entire low spectral polynomial via BMM and pinching continuity. Apply3.21 compact bounds,3.18 holomorphy,BJP exact simple spectral zero.

:::

:::proposition "v5:prop:critical-identification" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.ActualEta.literal_closed_funnel_exceptional_measure, WP.V5.Spectral.ActualEta.source_actual_exceptional_model_and_no_upper_atom, WP.V5.Spectral.ActualEta.source_actual_exceptional_model_identification, WP.V5.Spectral.ActualEta.joint_literal_closed_funnel_exceptional_measure") (uses := "v5:def:funnel-model")
%%%
source := { document := "paper-v5", spans := #[{ page := "82", pdf := some { path := "source/paper-v5.pdf" }, anchor := "prop:critical-identification", citation := "15.5 — Identification of the exceptional measure", text := some { path := "source/arxiv-v5/14e-critical-mean.tex", startLine := 239, endLine := 247 } }, { citation := "15.5 — Identification of the exceptional measure", text := some { path := "source/arxiv-v5/14e-critical-mean.tex", startLine := 249, endLine := 349 } }] }
%%%

*15.5 — Identification of the exceptional measure.*

With $`x_s=f(i(\delta(s)-1/2))`,
$$`
 \eta_2=\int_0^\infty w(s)\delta_{x_s}\,ds\quad\hbox{on }(1,a].
`
In particular it has no atom at $`a`, and the physical mean measure
in Proposition (source prop:critical-mean) is $`\nu_c`.

*Parameters and scope.* For the fixed admissible multiplier, x\_s=f(i(delta(s)-1/2)); equality of measures on(1,a\] including endpoint a. No cusp-scale hypothesis; coefficient normalization w=sinh(s/2)/(4pi^2).

*Formalization boundary.* The actual exceptional measure is the image of the positive physical waist density under the literal multiplier. The equality to the model pushforward fixes the energy coordinate and leaves no atom at the upper endpoint. The mean uses the factor c squared over two.
:::

:::proof "v5:prop:critical-identification" (uses := "v5:claim:critical-cauchy-jump, v5:claim:funnel-model-spectrum, v5:eq:critical-orbital-identity")

Regularized log zeta splits its Laplace transform A into model resolvent M\_S and holomorphic H. Represent the Cauchy transform of T2 by Fourier inversion on an absolutely convergent line. Compute model residues. Deform only finite central segment of H, preserving convergent tails; holomorphic continuation of difference through(b,infty) forces distributional vanishing, including endpoint atoms/derivatives. Divide by x and let b down1.

:::

:::proposition "v5:eq:critical-zeta-regularization" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.ZetaSplit.literal_closed_funnel_logDerivative, WP.V5.Spectral.ZetaSplit.joint_literal_closed_funnel_logDerivative")
%%%
source := { document := "paper-v5", spans := #[{ page := "82", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:critical-zeta-regularization", citation := "15.14 — Uniform logarithmic derivative after pinching regularization", text := some { path := "source/arxiv-v5/14e-critical-mean.tex", startLine := 249, endLine := 266 } }] }
%%%

*15.14 — Uniform logarithmic derivative after pinching regularization.*

We keep the infinite contour tails on an absolutely convergent line.
This avoids a uniform high-frequency scattering estimate for pinching
surfaces. By Lemma (source rev:lem-schulze-pinching), for every $`S>0` the
function $`Z_s/(D_sN_s)` is holomorphic and zero-free in $`\Re z>1/2` and
bounded above and away from zero on each compact subset, uniformly for
$`0<s\le S`. Cauchy's estimate for its derivative on slightly larger
compact sets, divided by the lower bound, therefore gives
$$`
 \frac{Z_s'}{Z_s}(z)
  =\frac{2z-1}{\beta(s)-z(1-z)}+\frac{D_s'}{D_s}(z)+E_s(z),
`
where $`E_s` is locally uniformly bounded and holomorphic, including
the pinching limit. The elementary series
$`D_s'/D_s=2\sum_{k\ge1}s e^{-zks}/(1-e^{-ks})` is
$`O_K(1+|\log s|)` on each compact $`K\subset\{\Re z>1/2\}`:
split at $`ks=1` and bound the first part by a harmonic sum.
This is integrable against $`w(s)\,ds` at zero.

*Parameters and scope.* Each compact K in Re z>1/2 and fixed 0<s<=S; E\_s holomorphic and locally uniformly bounded; D\_s prime /D\_s=O\_K(1+|log s|).

*Formalization boundary.* The logarithmic derivative on the right half-plane is split for the same zeta function and actual waist family, retaining the simple spectral contribution and the uniform compact estimates on the regularized part.
:::

:::proof "v5:eq:critical-zeta-regularization" (uses := "v5:rev:lem-schulze-pinching")

Use two-sided pinching bounds, Cauchy derivative estimate, and the harmonic-series split ks<=1 versus ks>1.

:::

:::proposition "v5:eq:critical-zeta-split" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.ZetaSplit.literal_closed_funnel_zeta_integral_split, WP.V5.Spectral.ZetaSplit.joint_literal_closed_funnel_zeta_integral_split")
%%%
source := { document := "paper-v5", spans := #[{ page := "82", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:critical-zeta-split", citation := "15.15 — Spectral-pole plus holomorphic-tail decomposition", text := some { path := "source/arxiv-v5/14e-critical-mean.tex", startLine := 268, endLine := 290 } }] }
%%%

*15.15 — Spectral-pole plus holomorphic-tail decomposition.*

For $`\Re z>1` define
$$`
 A(z)=\int_0^\infty w(s)\frac{Z_s'}{Z_s}(z)\,ds.
`
The preceding bound and Lemma (source lem:funnel-long-waist) give
absolute convergence. By the Euler product and
(source eq:critical-orbital-identity), $`A` is the Laplace transform
$`\int_0^\infty e^{-(z-1/2)u}\,\mathcal M(du)` of the positive
orbital measure defining $`\Lambda_2` on positive lengths. Hence
$`|A(\sigma+iy)|\le A(\sigma)` for $`\sigma>1`.
For any $`\sigma_0>1/2`, choose $`S` large using
Lemma (source lem:funnel-long-waist). Then
$$`
 A(z)=M_S(z)+H(z),\qquad
 M_S(z)=\int_0^S w(s)\frac{2z-1}{\beta(s)-z(1-z)}\,ds,
`
where $`H` is holomorphic on a half-plane slightly larger than
$`\Re z\ge\sigma_0`. This follows from
(source eq:critical-zeta-regularization) near zero, ordinary compact
family continuity for positive bounded waists, and the absolutely
convergent large-waist tail. Initially the equality holds for
$`\Re z>1`; elsewhere it specifies the regularized continuation.
No growth assertion for $`H` in a whole vertical strip is needed.

*Parameters and scope.* For every sigma0>1/2 choose S sufficiently large; A originally defined on Re z>1; H continues to a neighborhood of Re z>=sigma0. No whole-strip growth assertion.

*Formalization boundary.* The original integral on the half-plane of absolute convergence has a finite waist part and a holomorphic remainder. The continuation is made on the smaller half-plane with the threshold and cutoff chosen before the integration variable.
:::

:::proof "v5:eq:critical-zeta-split" (uses := "v5:eq:critical-orbital-identity, v5:eq:critical-zeta-regularization, v5:lem:funnel-long-waist")

Integrate the regularized logarithmic derivative near zero, use ordinary positive-waist family continuity, and the absolutely convergent large-waist word tail.

:::

:::proposition "v5:eq:critical-cauchy-contour" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.ModelDistribution.literal_closed_funnel_cauchy_contour, WP.V5.Spectral.ModelDistribution.joint_literal_closed_funnel_cauchy_contour")
%%%
source := { document := "paper-v5", spans := #[{ page := "82", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:critical-cauchy-contour", citation := "15.16 — Cauchy transform represented on an absolutely convergent line", text := some { path := "source/arxiv-v5/14e-critical-mean.tex", startLine := 292, endLine := 305 } }] }
%%%

*15.16 — Cauchy transform represented on an absolutely convergent line.*

Put $`F(z)=f(i(z-1/2))` and let
$`B(v)=\mathscr T_2((v-x)^{-1})`, for $`v\notin[0,a]`.
The moment identity (source eq:critical-weighted-distribution) gives
$`B(v)=\sum_{j\ge1}\Lambda_2(h^{*j})v^{-j}` near infinity.
Fourier inversion shifted to $`\Im r=\sigma-1/2`, followed by
integration against $`\mathcal M`, yields, for real $`v>F(\sigma)`,
$$`
 B(v)=\frac1{2\pi i}\int_{\sigma-i\infty}^{\sigma+i\infty}
                  \frac{F(z)}{v-F(z)}A(z)\,dz.
`
Indeed $`h^{*j}(u)=(2\pi)^{-1}\int f(r+i(\sigma-1/2))^j
 e^{iru-(\sigma-1/2)u}\,dr`; set $`z=\sigma-ir` and reverse
orientation. The bound $`|F(\sigma+iy)|\le F(\sigma)<v` and
rapid vertical decay justify every interchange and the geometric sum.

*Parameters and scope.* sigma>1, real v>F(sigma), F(z)=f(i(z-1/2)), B(v)=T2((v-x)^-1).

*Formalization boundary.* The second difference of the actual marked WP functionals is represented on the original contour for each allowed real parameter. The integral is absolutely convergent and retains the orientation and the reciprocal two pi factor.
:::

:::proof "v5:eq:critical-cauchy-contour" (uses := "v5:eq:critical-zeta-split, v5:ext:fourier, v5:rev:lem-huang-exceptional")

Shift Fourier inversion, use orbital Laplace-transform bound |A(sigma+iy)|<=A(sigma), rapid decay and the geometric series; all interchanges absolutely converge.

:::

:::proposition "v5:eq:critical-model-cauchy" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.ModelCauchy.literal_closed_funnel_model_cauchy")
%%%
source := { document := "paper-v5", spans := #[{ page := "82", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:critical-model-cauchy", citation := "15.17 — Residue computation for the model resolvent", text := some { path := "source/arxiv-v5/14e-critical-mean.tex", startLine := 307, endLine := 319 } }] }
%%%

*15.17 — Residue computation for the model resolvent.*

The $`M_S` contribution to (source eq:critical-cauchy-contour) is
$$`
 \int_0^S w(s)\frac{x_s}{v-x_s}\,ds.
`
For fixed $`s`, its resolvent factor is
$`1/(z-\delta(s))+1/(z-(1-\delta(s)))`.
Shift to $`\Re z=1/2`. Only the pole $`\delta(s)` is crossed, with
residue $`x_s/(v-x_s)`; the new vertical integral is zero because
$`F(1/2+iy)=f(y)` is even, while the resolvent factor is odd in $`y`.
Horizontal contributions vanish by rapid decay, and $`v-F` has no
zero in the strip. Integration over $`0<s\le S` is legitimate since
$`\delta(s)` stays uniformly above $`1/2` there, including its limit
$`1` at zero. This also checks the residue and orientation factors.

*Parameters and scope.* Fixed finite S and real v large enough; x\_s=f(i(delta(s)-1/2)); delta(s) uniformly >1/2 on (0,S\] including pinching endpoint.

*Formalization boundary.* The original model identity proves integrability of the line and residue terms and their equality on the finite physical waist interval. The multiplier uses the actual exponent with the stated orientation.
:::

:::proof "v5:eq:critical-model-cauchy" (uses := "v5:claim:funnel-model-spectrum")

Shift Re z from sigma to1/2; cross only delta(s), residue x\_s/(v-x\_s). The new line integral is zero by parity; rapid decay removes horizontal edges.

:::

:::lemma_ "v5:claim:critical-cauchy-jump" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.ModelDistribution.literal_closed_funnel_cauchy_remainder, WP.V5.Spectral.ModelDistribution.literal_closed_funnel_cauchy_jump, WP.V5.Spectral.ModelDistribution.joint_literal_closed_funnel_cauchy_remainder, WP.V5.Spectral.ModelDistribution.joint_literal_closed_funnel_cauchy_jump")
%%%
source := { document := "paper-v5", spans := #[{ page := "83", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Finite contour deformation identifies the whole exceptional measure", text := some { path := "source/arxiv-v5/14e-critical-mean.tex", startLine := 321, endLine := 348 } }] }
%%%

*Unnumbered — Finite contour deformation identifies the whole exceptional measure.*

Fix $`1<b<a` and choose $`\sigma_0>1/2` so $`F(\sigma_0)<b`.
Choose $`S` as in (source eq:critical-zeta-split), also ensuring
$`\delta(s)<\sigma_0` for $`s>S`. Choose $`R` so large that $`|F|<b`
on the horizontal segments at heights $`\pm R` in
$`\sigma_0\le\Re z\le\sigma`, and on the two tails
$`\Re z=\sigma`, $`|\Im z|\ge R`.
Deform only the central segment of the $`H` integral to
$`\Re z=\sigma_0`, retaining those two original infinite tails and
connecting them by the horizontal segments. On this contour $`|F|<b`.
The resulting integral $`D(v)` is holomorphic for $`|v|>b`:
the finite pieces are compact, and on the tails $`H=A-M_S` is bounded
and $`F` decays rapidly. Finite contour deformation for large real $`v`
and then analytic continuation give
$$`
 B(v)-\int_0^S w(s)\frac{x_s}{v-x_s}\,ds=D(v).
`
Thus the Cauchy transform of
$`\mathscr T_2-\int_0^S w(s)x_s\delta_{x_s}\,ds` continues
holomorphically through $`(b,\infty)`. The distributional jump formula
implies that this distribution vanishes there: the difference of its
upper and lower boundary values is $`-2\pi i` times the distribution,
by convolution with the Poisson approximate identity.
This argument includes a neighborhood of $`a`, excluding endpoint
atoms and their derivatives. Divide by the nonzero coordinate $`x`.
Since $`s>S` implies $`x_s<b`, and $`b>1` was arbitrary,
(source eq:critical-eta-identification) follows. Finally $`\beta(s)>0`
for $`s>0`, so there is no mass at zero energy; the factor $`c^2/2`
in Proposition (source prop:critical-mean) gives exactly $`\nu_c`.

*Parameters and scope.* For every1<b<a choose sigma0>1/2 with F(sigma0)<b, S large, finite height R; Cauchy transform difference extends through(b,infty), including a.

*Formalization boundary.* The original contour tails are retained in the holomorphic remainder on the exterior disk. The jump on every test supported above q uses the Poincare exponent of the actual waist, with the multiplier factor retained. The identification in Proposition 15.5 removes the weight and checks the endpoint.
:::

:::proof "v5:claim:critical-cauchy-jump" (uses := "v5:eq:critical-cauchy-contour, v5:eq:critical-model-cauchy, v5:eq:critical-zeta-split, v5:ext:cauchy-distribution-jump, v5:lem:funnel-long-waist")

Deform only central H-contour, keep original infinite tails where A is bounded. Holomorphic extension and distributional jump annihilate difference; divide by x and let b down1. No high-frequency scattering uniformity is assumed.

:::

:::lemma_ "v5:lem:critical-funnels" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.AllPantsNeighborhood.all_original_pants_neighborhood_measurable_envelope, WP.V5.Stage1.AllPantsNeighborhood.joint_all_original_pants_neighborhood_measurable_envelope") (uses := "v5:def:wp-random-surface")
%%%
source := { document := "paper-v5", spans := #[{ page := "83", pdf := some { path := "source/paper-v5.pdf" }, anchor := "lem:critical-funnels", citation := "15.6 — Deep disjoint model neighborhoods", text := some { path := "source/arxiv-v5/14f-critical-localization.tex", startLine := 16, endLine := 21 } }, { citation := "15.6 — Deep disjoint model neighborhoods", text := some { path := "source/arxiv-v5/14f-critical-localization.tex", startLine := 23, endLine := 52 } }] }
%%%

*15.6 — Deep disjoint model neighborhoods.*

Fix $`0<d<S<\infty` and $`R<\infty`. If $`n/\sqrt g\to c>0`,
with probability tending to one every two-cusp pants of waist length
in $`[d,S]` has an embedded exterior funnel neighborhood of radius $`R`,
and all these enlarged pants are pairwise disjoint.

*Parameters and scope.* Each fixed0<d<S<infty,R<infty along n/sqrt(g)->c>0; probability tends1 simultaneously for all two-cusp pants waists in\[d,S\].

*Formalization boundary.* The marked WP source supplies one measurable exceptional set controlling every waist in the interval. Outside it the enlarged pants neighborhoods are embedded and pairwise disjoint, with the exceptional probability tending to zero.
:::

:::proof "v5:lem:critical-funnels" (uses := "v5:lem:critical-complex, v5:lem:critical-cuts")

Exclude intersecting waists by critical-complex. First normal collar failure gives essential short returning/connecting arc; thicken,tighten,fill peripherals to finite cut witnesses of <=2 edges,length<=4S+8R+1. Critical cut estimates suppress degree-two or >=3-cusp leaf types by g^-1/2; Markov excludes witnesses.

:::

:::proposition "v5:claim:funnel-collision-witness" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.LeafNeighborhood.moving_edge_first_exterior_arc_of_failure, WP.V5.Stage1.FixedEnergy.joint_collision_exterior_arc, WP.V5.Stage1.FixedEnergy.joint_collision_planar_cut")
%%%
source := { document := "paper-v5", spans := #[{ page := "83", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — A deterministic short-arc witness for funnel failure", text := some { path := "source/arxiv-v5/14f-critical-localization.tex", startLine := 24, endLine := 43 } }] }
%%%

*A deterministic short-arc witness for funnel failure.*

Fix $`0<d<S<\infty` and $`R<\infty`. Starting with pairwise disjoint two-cusp pants waists in \[d,S\], a first self-return or collision of their exterior normal collars before radius R supplies an embedded essential complementary arc of length at most 2R, joining one waist to itself or two distinct waists. If the ambient genus is sufficiently large that the planar neighborhood cannot be the whole surface, tightening produces type (0,2,2), or (0,a,1) with a>=3 after peripheral filling, or (0,4,1). Retain repeated incidences of a common cut edge; the total cut length is at most $`4S+8R+1`.

*Parameters and scope.* Deterministic finite-area hyperbolic surface with the stated proper planar-neighborhood condition Initially disjoint waists in a fixed compact length interval; fixed exterior radius R

*Formalization boundary.* A first collision of the physical neighborhoods gives a projected embedded exterior arc of length strictly below twice the radius. The companion cut keeps both incidences of a repeated edge, the three planar alternatives and the total length bound on the same WP surface.
:::

:::proof "v5:claim:funnel-collision-witness" (uses := "v5:ext:collar, v5:ext:geodesic-uniqueness, v5:ext:short-filling")

Use the explicit cyclic funnel normal coordinates, absence of focal points and the first-collision arc. A boundary-parallel arc cannot cause the failure. Classify and tighten its planar regular neighborhood. This primitive asserts no random probability or expected-count rate.

:::

:::lemma_ "v5:claim:critical-model-count-ui" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.PantsEnergy.original_literal_waist_energy_PPP, WP.V5.Stage1.PantsUI.full_pants_second_moment_tendsto, WP.V5.Stage1.PantsUI.full_pants_second_moment_uniform_bound, WP.V5.Stage1.PantsUI.literal_energy_counts_asymptotic_uniform_integrability, WP.V5.Stage1.PantsUI.literal_energy_count_mean_tendsto, WP.V5.Stage1.EnergyFinitePPP.lowEnergy_poisson_allFinite, WP.V5.Stage1.ModelCountUI.original_small_waist_expected_quadratic, WP.V5.Stage1.ModelCountUI.original_literal_model_count_laws, WP.V5.Stage1.PantsEnergy.joint_original_literal_waist_energy_PPP, WP.V5.Stage1.PantsUI.joint_full_pants_second_moment_tendsto, WP.V5.Stage1.PantsUI.joint_full_pants_second_moment_uniform_bound, WP.V5.Stage1.PantsUI.joint_literal_energy_counts_asymptotic_uniform_integrability, WP.V5.Stage1.ModelCountUI.joint_original_small_waist_expected_quadratic, WP.V5.Stage1.ModelCountUI.joint_original_literal_model_count_laws")
%%%
source := { document := "paper-v5", spans := #[{ page := "84", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Model-count convergence and uniform integrability", text := some { path := "source/arxiv-v5/14f-critical-localization.tex", startLine := 54, endLine := 67 } }] }
%%%

*Unnumbered — Model-count convergence and uniform integrability.*

We now show that the localized model states give a lower bound for the
actual eigenvalue count; together with the mean computed above, this
lower bound forces count matching. Write $`N_X(t)=\Xi_X([0,t])` and
$`Z_g(t)=\#\{s\in\mathcal Q_X:\beta(s)\le t\}`, where
$`\mathcal Q_X` is the pants-waist process. At every continuity
threshold of $`\nu_c`, the waist-process limit of
Lemma (source lem:critical-skeleton) and the factorial-moment bounds in
its proof give convergence in distribution and uniform integrability of
$`Z_g(t)`. Indeed the boundary of $`\{s:\beta(s)\le t\}` lies in
$`\{0\}\cup\{\beta=t\}`, which is $`\mu_c`-null; $`\beta(s)\le t` forces
$`s\le S_t`, and the second moment is bounded by that of
$`\mathcal Q_X([0,S_t])`.
The expected number of waists below $`d` is $`O_c(d^2)`, uniformly for
large $`g`, by the same integration formula.

*Parameters and scope.* At each continuity threshold t<1/4 of nu\_c, Z\_g(t) converges to Xi\_c(\[0,t\]), means converge, bounded second moments imply UI; waists<d have mean O\_c(d^2).

*Formalization boundary.* The actual waist process and its energy counts use the same marked WP family. Second moments converge and are bounded on each fixed interval. The uniform integrability estimate retains every threshold below the given cutoff, and the small waist estimate is quadratic.
:::

:::proof "v5:claim:critical-model-count-ui" (uses := "v5:claim:funnel-model-spectrum, v5:lem:critical-skeleton, v5:lem:funnel-long-waist")

Funnel large-waist endpoint confines relevant waists to\[0,S\_t\]; continuity of beta makes boundary null at continuity t; skeleton factorial moment bounds control second moment.

:::

:::definition "v5:def:critical-model-counts" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Stage1.LocalizedLowerCount.original_critical_physical_and_waist_counts, WP.V5.Stage1.LocalizedLowerCount.original_critical_count_eq_source") (uses := "v5:def:funnel-model, v5:def:low-spectrum")
%%%
source := { document := "paper-v5", spans := #[{ page := "84", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Actual spectral counts and model counts", text := some { path := "source/arxiv-v5/14f-critical-localization.tex", startLine := 54, endLine := 67 } }] }
%%%

*Unnumbered — Actual spectral counts and model counts.*

For $`0<t<1/4` put $`N_X(t)=\Xi_X([0,t])` and $`Z_g(t)=\#\{s\in\mathcal Q_X:\beta(s)\le t\}`, with all pants multiplicities retained. The convergence and uniform integrability of these model counts are separate results.

*Parameters and scope.* 0<t<1/4; N\_X(t)=Xi\_X(\[0,t\]); Z\_g(t) counts pants waists with beta(s)<=t. Distribution and moment assertions in the passage are proved using the skeleton and are recorded separately.

*Formalization boundary.* The original register links the definition to the listed declarations. Applications must identify the realization and its normalization. The initial proof depended on unproved inputs. The same actual closed operator carries the original positive subquarter point measure with multiplicities. Its Borel prefix count and the true simple pants waist count use the original beta and include the zero threshold. The previous stable WP lower-count variable agrees with this definition. The old blanket spectral regularity structure is removed, and the recorded ordinary operator and waist inputs remain.
:::

:::proof "v5:def:critical-model-counts"

Definition/notation only;embedded existence or spectral identities are separately recorded as result inputs.

:::

:::lemma_ "v5:rev:lem-localized-lower-count" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.LocalizedLowerCount.literal_localized_lower_count_probability, WP.V5.Stage1.LocalizedLowerCount.literal_pants_energy_count_eq, WP.V5.Stage1.LocalizedLowerCount.localized_lower_count_probability_tendsto_one, WP.V5.Stage1.LocalizedLowerCount.localized_lower_count_failure_tendsto_zero, WP.V5.Stage1.LocalizedLowerCount.pantsEnergyCount, WP.V5.Stage1.LocalizedLowerCount.sourcePositiveCount, WP.V5.Stage1.LocalizedLowerCount.modelEnergy_prefix_cutoff, WP.V5.Stage1.LocalizedLowerCount.pantsEnergyCount_measurable, WP.V5.Stage1.LocalizedLowerCount.sourcePositiveCount_measurable, WP.V5.Stage1.PantsTrimming.original_pants_two_cutoff_trimming, WP.V5.Stage1.LocalizedLowerCount.joint_literal_localized_lower_count_probability") (uses := "v5:def:funnel-model, v5:def:low-spectrum, v5:def:wp-random-surface")
%%%
source := { document := "paper-v5", spans := #[{ page := "84", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem-localized-lower-count", citation := "15.7 — Localized lower count", text := some { path := "source/arxiv-v5/14f-critical-localization.tex", startLine := 69, endLine := 75 } }, { citation := "15.7 — Localized lower count", text := some { path := "source/arxiv-v5/14f-critical-localization.tex", startLine := 77, endLine := 106 } }] }
%%%

*15.7 — Localized lower count.*

Suppose $`n/\sqrt g\to c\in(0,\infty)`. Then
$$`
 \mathbb P\{N_X(t)\ge Z_g(t-\eta)\}\longrightarrow1,
 \qquad 0<\eta<t<1/4.
`

*Parameters and scope.* n/sqrt(g)->c in(0,infty); every0<eta<t<1/4; probability N\_X(t)>=Z\_g(t-eta) tends1.

*Formalization boundary.* The original pants energy count at the lowered threshold is bounded by the actual positive spectral count with probability tending to one for every allowed positive margin. The original WP cuts and spectral regularity are used together.
:::

:::proof "v5:rev:lem-localized-lower-count" (uses := "v5:claim:critical-model-count-ui, v5:eq:critical-constant-projection, v5:ext:minmax, v5:lem:critical-funnels, v5:lem:funnel-long-waist")

Approximate model ground states in H1 on fixed\[d,S\], transport locally and finite-cover for uniform compact support/L1 bound. Transplant disjointly. Project off constants while retaining energy; norm loss<=kC/area. Minmax gives k positive modes for bounded k, tightness removes bound. Large-waist endpoint and expected small-waist O(d^2) remove cutoffs.

:::

:::proposition "v5:eq:critical-constant-projection" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.FunnelModes.actual_critical_constant_projection")
%%%
source := { document := "paper-v5", spans := #[{ page := "84", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:critical-constant-projection", citation := "15.19 — Constant projection preserves a localized trial space", text := some { path := "source/arxiv-v5/14f-critical-localization.tex", startLine := 77, endLine := 105 } }] }
%%%

*15.19 — Constant projection preserves a localized trial space.*

For each compact waist interval $`[d,S]` and $`\epsilon>0`, choose
normalized compactly supported form-domain states $`v_s` on $`F_s` with
Rayleigh quotient at most $`\beta(s)+\epsilon`. Their supports may
be taken in uniformly bounded funnel radius and cusp heights, and
$`(\int|v_s|)^2\le C` uniformly. To see this, approximate a ground
state at each fixed parameter in $`H^1` by a smooth compactly supported
function, transport it to neighboring marked metrics, and use continuity
of its norm, energy and $`\beta`. A finite cover of $`[d,S]` supplies
common bounds; no uniformity down to $`s=0` is required.

On the event of Lemma (source lem:critical-funnels), transplant the states
of $`k` selected pants into $`X`; they have disjoint supports. For
$`u=\sum a_i v_i` and the projection $`P` off the global constant,
$$`
 \|Pu\|_2^2\ge
 \left(1-\frac{kC}{\operatorname{area}(X)}\right)\sum_i|a_i|^2,
 \qquad \mathcal E(Pu)=\mathcal E(u).
`
Thus, if all selected energies are at most $`t-\eta`, use trial error
$`\eta/2` and let $`g\to\infty`. For bounded $`k`, the projection is
injective and all projected Rayleigh quotients are below $`t`, so
min--max gives $`k` positive eigenvalues, without losing a mode to the
constant. Tightness of pants counts removes the bound on $`k`. Removing
the lower waist cutoff $`d` and using the deterministic upper cutoff
$`S_t` of Lemma (source lem:funnel-long-waist) gives
(source eq:critical-lower-count).
More precisely, the failure probability first has limit superior
$`O_c(d^2)`; let $`d\downarrow0` to obtain the displayed limit.

*Parameters and scope.* Fixed \[d,S\], epsilon>0; normalized compact trial v\_s have energy<=beta+epsilon and (integral |v\_s|)^2<=C; k disjoint copies; P projects off constants.

*Formalization boundary.* Removing the constant preserves the actual Dirichlet energy. For normalized states with disjoint supports and squared L¹ norm bounded by C the squared mass is at least (1−kC/area) times the sum of squared coefficients.
:::

:::proof "v5:eq:critical-constant-projection" (uses := "v5:claim:funnel-model-spectrum")

Compact-parameter transport and finite cover give uniform C. Cauchy-Schwarz bounds constant component by kC/area; constants have zero energy.

:::

:::lemma_ "v5:claim:critical-count-matching" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.CriticalMoving.Wrappers.original_critical_ordered_spectrum, WP.V5.Task2.CriticalMoving.Wrappers.source_orderedCriticalEnergy_eq_original, WP.V5.Task2.CriticalMoving.Wrappers.source_arbitrary_genus_actual_count_matching_and_spectrum, WP.V5.Stage1.HuangPrefixCDF.actual_huang_prefix_cdf_upper, WP.V5.Stage1.SharpCountMatching.actual_prefix_L1_matching_of_actual_eta_identity, WP.V5.Stage1.ActualEtaMatching.source_actual_prefix_L1_matching, WP.V5.Task2.CriticalMoving.Wrappers.joint_original_critical_ordered_spectrum, WP.V5.Task2.CriticalMoving.Wrappers.joint_source_arbitrary_genus_actual_count_matching_and_spectrum")
%%%
source := { document := "paper-v5", spans := #[{ page := "84", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Critical L1 count matching and total-spectrum limit", text := some { path := "source/arxiv-v5/14f-critical-localization.tex", startLine := 108, endLine := 147 } }] }
%%%

*Unnumbered — Critical L1 count matching and total-spectrum limit.*

Propositions (source prop:critical-mean) and
(source prop:critical-identification) give
$`\mathbb E\Xi_X\to\nu_c` vaguely on $`[0,1/4)`. This is a two-sided
limit of the mean measure: at every continuity threshold $`t` of $`\nu_c`
it gives $`\mathbb EN_X(t)\to\nu_c([0,t])`. In the count matching below it
is used as the upper half, through the first term on the right of the
$`L^1` identity, while the lower half is supplied by the localized lower
count of Lemma (source rev:lem-localized-lower-count).
Take a continuity threshold $`t` and choose $`t-\eta` also to be one.
On the good event in (source eq:critical-lower-count),
$$`
 (Z_g(t)-N_X(t))_+\le Z_g(t)-Z_g(t-\eta).
`
On its complement the left side is at most $`Z_g(t)`, whose uniform
integrability makes that contribution vanish. First let $`g\to\infty`
and then $`\eta\downarrow0`. The limiting expected increment vanishes,
so $`\mathbb E(Z_g(t)-N_X(t))_+\to0`. Since both expected counts
converge to $`\nu_c([0,t])`, the identity
$$`
 \mathbb E|N_X(t)-Z_g(t)|
 =\mathbb E N_X(t)-\mathbb E Z_g(t)
                    +2\mathbb E(Z_g(t)-N_X(t))_+
`
proves $`L^1` matching. Finitely many thresholds give joint count
convergence; local mean bounds give tightness on $`[0,1/4)`.
This proves the point-process assertion. It does not assume uniform
integrability of the actual spectral counts.

The pushforward of a Poisson random measure is Poisson, with intensity
(source eq:critical-energy-intensity). Its void probability is
(source eq:critical-gap-law). The measure is locally finite at zero
and has no atom there. Its total mass is infinite, since every
$`\beta(s)<1/4` while $`\int_0^\infty\sinh(s/2)\,ds=\infty`.
It follows that $`0<G_c<1/4` almost surely. Count convergence at
continuity thresholds now gives convergence of the gap, including
the possible value $`1/4` for a finite surface without small positive
eigenvalues. The same argument gives convergence of every fixed
ordered small eigenvalue to the corresponding Poisson order statistic;
each such eigenvalue exists with probability tending to one.

*Parameters and scope.* Every continuity threshold0<t<1/4; E|N\_X(t)-Z\_g(t)|->0, joint finite threshold counts and vague process convergence.

*Formalization boundary.* The actual source has vanishing expected absolute count difference and joint agreement at any finite list of continuity thresholds. The same WP probabilities give the vague mean, full Poisson law, gap convergence, ordered eigenvalues and their existence with probability tending to one.
:::

:::proof "v5:claim:critical-count-matching" (uses := "v5:claim:critical-model-count-ui, v5:prop:critical-identification, v5:prop:critical-mean, v5:rev:lem-localized-lower-count")

Use two-sided mean and lower shifted count; UI of model counts controls bad-event contribution; send g then eta. Mapping/void probabilities give gap and order-statistic limits without assuming UI of actual spectral counts beforehand.

:::

:::lemma_ "v5:claim:cusp-annulus-orthogonality" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.CuspFourier.unit_annulus_observation_cuspidal_orthogonal, WP.V5.Stage1.CuspFourier.unit_annulus_cuspidal_eigencombination_zero, WP.V5.Stage1.CuspFourier.embedded_physical_annulus_observation_cuspidal_orthogonal, WP.V5.Stage1.CuspFourier.embedded_physical_annulus_cuspidal_eigencombination_zero") (uses := "v5:def:cusp-annulus-observation")
%%%
source := { document := "paper-v5", spans := #[{ page := "85", pdf := some { path := "source/paper-v5.pdf" }, citation := "Source convention or proof step — Cusp-annulus observations annihilate cusp-form combinations", text := some { path := "source/arxiv-v5/14f-critical-localization.tex", startLine := 158, endLine := 163 } }, { citation := "Source convention or proof step — Cusp-annulus observations annihilate cusp-form combinations", text := some { path := "source/arxiv-v5/appQa-edge-type-moments.tex", startLine := 121, endLine := 124 } }] }
%%%

*Cusp-annulus observations annihilate cusp-form combinations.*

Let $`X` be a complete connected finite-area hyperbolic surface with cusps, and let $`A` be a compact nondegenerate annulus in an embedded cusp cylinder, bounded by horocycles of length at most one. For every cuspidal Laplace eigenfunction $`u` and the normalized observation $`h_A`, $`\langle u,h_A\rangle=0`. Consequently, for every finite collection of cuspidal eigenfunctions $`u_1,\ldots,u_m` and complex scalars $`a_1,\ldots,a_m`, $`\langle\sum_{j=1}^m a_j u_j,h_A\rangle=0`. No equality or separation of their eigenvalues is required.

*Parameters and scope.* An actual complete connected finite-area cusped hyperbolic X; any annulus A as in the observation definition; any cuspidal eigenfunctions, including embedded cusp-form eigenvalues. The result has no subquarter restriction.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The original normalized annulus annihilates the actual closed cuspidal subspace, including the height-one boundary case. Finite combinations can use different eigenvalues. The actual half-open period injectivity follows from the already proved wide cusp geometry.
:::

:::proof "v5:claim:cusp-annulus-orthogonality" (uses := "v5:ext:spectral-resolution")

Use the existing classical Fourier fact in v5:ext:spectral-resolution: the constant Fourier coefficient of a cusp eigenfunction, zero near infinity, vanishes throughout its embedded cusp cylinder by its zeroth Fourier ODE. In width-one cusp coordinates dA=y^(-2) dx dy, integrate over the periodic coordinate first to obtain integral\_A u dA=0. Division by sqrt(area A) gives the inner product, and finite linearity proves the combination statement. This local integration consequence is a paper proof obligation, not a new external assumption.

:::

:::definition "v5:def:cusp-annulus-observation" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Stage1.CuspFourier.unitCuspAnnulusObservation, WP.V5.Stage1.CuspFourier.unit_annulus_compact, WP.V5.Stage1.CuspFourier.unit_annulus_area, WP.V5.Stage1.CuspFourier.unit_annulus_observation_coe, WP.V5.Stage1.CuspFourier.unit_annulus_observation_norm")
%%%
source := { document := "paper-v5", spans := #[{ page := "85", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Normalized cusp-annulus observation", text := some { path := "source/arxiv-v5/14f-critical-localization.tex", startLine := 158, endLine := 160 } }] }
%%%

*Unnumbered — Normalized cusp-annulus observation.*

For a compact nondegenerate annulus $`A` inside an embedded cusp cylinder, bounded by two horocycles of length at most one, define $`h_A=\mathbf1_A/\sqrt{\operatorname{area}(A)}` as an element of $`L^2(X,dA)`. The area is computed using the actual hyperbolic metric.

*Parameters and scope.* X is a hyperbolic surface with an embedded cusp cylinder. A is a compact nondegenerate annulus between two of its horocycles, each of length at most one; 0<area(A)<infinity.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The actual width-one quotient annulus includes both sides at heights 1 ≤ a < b, the full range of horocycle lengths at most one. Its hyperbolic area is 1/a − 1/b and its L² vector is the exact normalized indicator. No auxiliary embedding or measurability premise remains.
:::

:::proof "v5:def:cusp-annulus-observation"

Definition only. Orthogonality to cusp forms is the separate source-derived lemma v5:claim:cusp-annulus-orthogonality.

:::

:::lemma_ "v5:rev:lem-cusp-average-injective" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.IsometricTransplant.actual_isometric_observation_and_residual_window, WP.V5.Stage1.ObservedFamily.joint_source_compact_physical_observed_trials, WP.V5.Stage1.IsometricTransplant.joint_actual_isometric_observation_and_residual_window") (uses := "v5:def:funnel-model")
%%%
source := { document := "paper-v5", spans := #[{ page := "85", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:lem-cusp-average-injective", citation := "15.8 — Injectivity of the cusp-average map", text := some { path := "source/arxiv-v5/14f-critical-localization.tex", startLine := 165, endLine := 191 } }, { citation := "15.8 — Injectivity of the cusp-average map", text := some { path := "source/arxiv-v5/14f-critical-localization.tex", startLine := 195, endLine := 233 } }] }
%%%

*15.8 — Injectivity of the cusp-average map.*

(a) For every compact $`[d,S]\subset(0,\infty)` and $`\zeta>0`,
there are smooth compactly supported functions $`f_s` on $`F_s` and
compact cusp annuli $`A_s\subset P_s`, $`s\in[d,S]`, such that
$$`
 \langle f_s,h_{A_s}\rangle=1,\qquad
 \|(\Delta_{F_s}-\beta(s))f_s\|_2\le\zeta.
`
Their supports have uniformly bounded funnel radius and cusp heights.
No unit-norm condition on $`f_s` is imposed.

(b) Let $`0<b<t<1/4`. Suppose that $`k` models $`F_{s_1},\dots,F_{s_k}`
with energies $`\beta_i=\beta(s_i)\in[b,t-b]`, together with the functions
$`f_i=f_{s_i}` and annuli $`A_i=A_{s_i}` of (a), have been
transplanted isometrically into $`X` with pairwise disjoint supports, and
that $`\dim E=k` for $`E=\mathbf1_{(0,t]}(\Delta_X)L^2(X)`. Let $`P` be the
orthogonal projection onto $`E`, put $`Fa=\sum_ia_if_i` for
$`a\in\mathbb C^k`, and $`Tv=(\langle v,h_{A_i}\rangle)_{i\le k}`. Then
$`TF=I`, $`\|T\|\le1`, and
$$`
 \|(I-P)f_i\|_2\le\zeta/b,\qquad
 \|TPF-I\|\le\sqrt{k}\,\zeta/b.
`
If $`\sqrt k\,\zeta/b<1`, then $`T` is injective on $`E`, and $`E` consists
of residual eigenfunctions.

*Parameters and scope.* Part(a): each compact\[d,S\] in(0,infty),each zeta>0,smooth compact f\_s normalized by annulus observation1,operator residual<=zeta,uniform support; not unit norm. Part(b):0<b<t<1/4,k models beta\_i in\[b,t-b\],disjoint supports,dim E=k,E=spectral(0,t\],if sqrt(k)zeta/b<1 then residual.

*Formalization boundary.* The compact physical family gives a single support bound over the whole waist interval and exactly unit pairing against the normalized cusp annulus, with no norm constraint on the trial function. The actual closed graph and low eigenvalue splitting theorems supply the operator data. Under the stated isometric transplant and dimension conditions the original estimates imply injectivity and the residual window identity.
:::

:::proof "v5:rev:lem-cusp-average-injective" (uses := "v5:claim:cusp-annulus-orthogonality, v5:claim:funnel-model-spectrum, v5:ext:self-adjoint-spectral-projection, v5:ext:spectral-resolution")

Positive ground state divided by nonzero annulus average, compact end cutoffs with small derivatives and finite energy yield residual approximation; marked-metric continuity and finite cover give uniform compact supports. Orthonormal annuli give TF=I and normT<=1. Spectral distance b bounds complement projection; Frobenius/Cauchy bound gives norm(TPF-I)<=sqrt(k)zeta/b<1. Equal dimension gives observation injectivity; residual/cuspidal orthogonal decomposition and zero cusp averages exclude every cuspidal combination.

:::

:::lemma_ "v5:claim:critical-residual-exhaustion" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.CriticalMoving.Wrappers.original_critical_initial_ranks_are_residual, WP.V5.Stage1.UniformCuspidalExclusion.source_uniform_closed_cuspidal_window_along_sequences, WP.V5.Stage1.UniformCuspidalExclusion.source_cusp_window_zero_means_full_residual, WP.V5.Task2.CriticalMoving.Wrappers.literal_critical_orthogonal_spectrum, WP.V5.Task2.CriticalMoving.Wrappers.literal_critical_exceptional_spectrum, WP.V5.Stage1.UniformCuspidalExclusion.source_uniform_actual_cuspidal_exclusion, WP.V5.Stage1.PositiveCuspZeroDensity.actual_positive_cusp_zero_density_prefix_mean, WP.V5.Stage1.GapPhaseDiagram.actual_zero_density_gap_quarter, WP.V5.Task2.CriticalMoving.Wrappers.joint_original_critical_initial_ranks_are_residual, WP.V5.Stage1.UniformCuspidalExclusion.joint_source_uniform_actual_cuspidal_exclusion, WP.V5.Stage1.PositiveCuspZeroDensity.joint_actual_positive_cusp_zero_density_prefix_mean, WP.V5.Stage1.GapPhaseDiagram.joint_actual_zero_density_gap_quarter")
%%%
source := { document := "paper-v5", spans := #[{ page := "85", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Critical residual exhaustion and uniform cuspidal exclusion", text := some { path := "source/arxiv-v5/14f-critical-localization.tex", startLine := 235, endLine := 277 } }] }
%%%

*Unnumbered — Critical residual exhaustion and uniform cuspidal exclusion.*

$`\mathbb E|N_X(t)-Z_g(t)|\to0`, hence
$`\mathbb P\{N_X(t)=Z_g(t)\}\to1`. Also $`N_X(t)` is uniformly
integrable: $`Z_g(t)` has bounded second moment and their difference
tends to zero in $`L^1`.

Fix an arbitrarily small failure allowance $`\alpha>0`. By count
tightness choose $`K` so that $`Z_g(t)>K` has limiting probability at
most $`\alpha`. Choose $`d>0` so that a waist below $`d` occurs with
limiting probability at most $`\alpha`. Finally choose $`\eta>0`, with
$`t-\eta` a continuity point, so that a model energy in $`(t-\eta,t]`
occurs with limiting probability at most $`\alpha`. This follows from
mean convergence and $`\nu_c(\{t\})=0`. All remaining waists lie in
$`[d,S_t]`, and their energies lie in $`[\beta_{\min},t-\eta]`, where
$`\beta_{\min}=\min_{[d,S_t]}\beta>0`.

Put $`b=\min(\beta_{\min},\eta)` and choose
$`\zeta<b/(2\sqrt{\max(K,1)})`. The common support radius in
(source eq:critical-model-observation) is now fixed before $`g\to\infty`.
Lemma (source lem:critical-funnels) transplants these states and their
annuli into disjoint neighborhoods with probability tending to one.
On the count-matching event, $`k=Z_g(t)=\dim E`, so
Lemma (source rev:lem-cusp-average-injective)(b) makes $`E` residual; $`k=0`
is immediate. Let $`\alpha\downarrow0`. The cuspidal count in $`(0,t]`
vanishes in probability, and its domination by the uniformly integrable
$`N_X(t)` gives convergence to zero in mean.

For any fixed $`t_0<1/4`, choose a continuity threshold $`t\in(t_0,1/4)`.
Domination gives the same mean conclusion at $`t_0`, without assuming
that $`\nu_c` is atomless. Subtracting the cuspidal measure from the
total one proves the joint process and mean assertions in
(source eq:critical-residual-process).

If (source eq:critical-cuspidal-exclusion) failed, there would be a
sequence $`1\le n\le M\sqrt g` along which the expected cuspidal count
stays bounded away from zero. Pass to $`n/\sqrt g\to c\in[0,M]`.
For $`c>0` the preceding argument is a contradiction. For $`c=0`, the local count bound of
Appendix (source app:critical-trace), applied on the envelope
$`n+1\le(M+1)\sqrt g`, gives
$`\mathbb EN_X(1/4-\varepsilon)\le C_{M,\varepsilon}(n+1)^2/g\to0`
(compare Huang's total-count bound \[HuangGap, Theorem 1.1\]),
again a contradiction.

*Parameters and scope.* c>0 for residual process; for every fixed M,epsilon>0 supremum over1<=n<=M sqrt(g) expected cuspidal count <=1/4-epsilon tends0.

*Formalization boundary.* The joint WP source gives uniform cuspidal exclusion below one quarter and residual exhaustion of every fixed initial rank. The positive cusp estimate covers the zero density branch. The orthogonal and exceptional process limits use the same spectral realization.
:::

:::proof "v5:claim:critical-residual-exhaustion" (uses := "v5:claim:critical-count-matching, v5:claim:critical-local-count, v5:lem:critical-funnels, v5:rev:lem-cusp-average-injective")

L1 matching gives actual UI; discard high counts, tiny waists and thin threshold margins; uniform compact observation vectors and exact dimension make cusp-average map injective. Sequence compactness in n/sqrt(g) treats c>0; for c=0 use critical local mean bound.

:::

:::corollary "v5:cor:gap-phase-diagram" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.GapPhaseDiagram.original_actual_gap_phase_diagram, WP.V5.Stage1.GapPhaseDiagram.actual_fast_density_gap_zero_of_original_pants, WP.V5.Spectral.ShortPantsResidual.wp_actual_fast_density_gap_zero, WP.V5.Spectral.ShortPantsResidual.source_actual_gap_le_two_short_pants, WP.V5.Stage1.PositiveCuspZeroDensity.actual_positive_cusp_zero_density_prefix_mean_of_native_bruin, WP.V5.Stage1.GapPhaseDiagram.actual_zero_density_gap_quarter_of_native_bruin, WP.V5.Stage1.GapPhaseDiagram.joint_original_actual_gap_phase_diagram") (uses := "v5:def:low-spectrum, v5:def:wp-random-surface")
%%%
source := { document := "paper-v5", spans := #[{ page := "86", pdf := some { path := "source/paper-v5.pdf" }, anchor := "cor:gap-phase-diagram", citation := "15.9 — Gap phase diagram", text := some { path := "source/arxiv-v5/14f-critical-localization.tex", startLine := 288, endLine := 298 } }, { citation := "15.9 — Gap phase diagram", text := some { path := "source/arxiv-v5/14f-critical-localization.tex", startLine := 299, endLine := 315 } }] }
%%%

*15.9 — Gap phase diagram.*

For $`n=n(g)\ge1`, as $`g\to\infty`,
$$`
 G(X)\xrightarrow{\mathbb P}1/4\ \Longleftrightarrow\ n/\sqrt g\to0,
 \qquad
 G(X)\xrightarrow{\mathbb P}0\ \Longleftrightarrow\ n/\sqrt g\to\infty.
`
At $`n/\sqrt g\to c\in(0,\infty)` the limit is the nondegenerate
law (source eq:critical-gap-law). In particular there is no deterministic
limit in $`(0,1/4)`, for any sequence of cusp counts.

*Parameters and scope.* Every sequence n(g)>=1; g->infty; both iff statements,nondegenerate positive finite-c law,and no deterministic interior gap limit.

*Formalization boundary.* For all positive cusp sequences the actual first gap converges to one quarter exactly at zero density and to zero exactly at infinite density. At strictly positive finite density the law retains the explicit tail and nondegeneracy, excluding all deterministic interior limits.
:::

:::proof "v5:cor:gap-phase-diagram" (uses := "v5:cor:spectral, v5:ext:huang-subcritical-gap, v5:thm:critical-eigenvalues")

Huang supplies full iff convergence to1/4. Supercritical spectral corollary gives forward gap->0; bounded-ratio subsequence is contradicted by Huang at0 or critical positive G\_c. For interior proposed limit pass to ratio in compactified\[0,infty\]; endpoints and nondegenerate critical void law exclude it.

:::

:::proposition "v5:eq:critical-orbital-remainder" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.TypedCarrier.original_critical_orbital_remainder_of_native_cuts")
%%%
source := { document := "paper-v5", spans := #[{ page := "171", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:critical-orbital-remainder", citation := "J.1 — Canonical orbital expansion on every bounded critical envelope", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 26, endLine := 43 } }] }
%%%

*J.1 — Canonical orbital expansion on every bounded critical envelope.*

Fix $`M\ge1` and write $`\mathsf s=n+1\le M\sqrt g`; the letter $`s` is
reserved for waist lengths, as in Section (source sec:critical-eigenvalues).
Constants may depend on
$`M` and on the fixed multiplier, but not on $`g,n` or the expansion
order. There are $`\theta>0` and $`g_M` such that for $`g\ge g_M` and
$`\rho=R+\lceil T\rceil+1\le g^\theta`, the orbital expansion obeys
$$`
 \left|\mathbb E\mathcal O_H-\Omega(H)
                -\sum_{j=1}^R g^{-j}\kappa_{j,n}(H)\right|
 \le g^{-R-1}\mathsf s^{R+2}(C_M\rho)^{C_M\rho}
                  e^{3T}\|H\|_\infty,
`
for bounded even Borel $`H` supported in $`[-T,T]`. The functionals $`\mathcal O_H`,
$`\Omega` and $`\kappa_{j,n}` are recalled in
Definition (source rev:def-huang-orbital); the coefficients are precisely
those in \[HuangGap, Theorem 4.8\]. We justify the changed parameter
domain, including the retained kernels, before transferring this estimate
to the positive spectral trace.

*Parameters and scope.* Fix M>=1. There exist theta>0,g\_M,C\_M; all g>=g\_M, s=n+1<=M sqrt(g), R>=0, T>=0, rho=R+ceil(T)+1<=g^theta; bounded even Borel H supported \[-T,T\].

*Formalization boundary.* The source and declaration links were checked. Full verification of the registered proofs and their geometric or analytic inputs is pending. The native cut producer constructs the original orbital carrier on one compatible WP source. Its proof gives the total orbital identity and all-cutoff integrability, uses the original coefficients, and applies to every bounded even Borel test on the printed critical cusp window.
:::

:::proof "v5:eq:critical-orbital-remainder" (uses := "v5:claim:critical-kernel-error, v5:ext:huang-normalized-carrier, v5:rev:lem-huang-records")

First prove critical carrier and separating tails; check retained-record linear thresholds and whole-carrier exclusion; integrate kernels with the original canonical coefficients.

:::

:::definition "v5:rev:def-huang-orbital" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Spectral.CriticalCountProof.original_orbital_coefficients_J1, WP.V5.Spectral.CriticalCountProof.original_polynomial_coefficients_J4_J5, WP.V5.Spectral.CriticalCountProof.huang_original_polynomial_fourier, WP.V5.Spectral.CriticalCountProof.huang_original_fourier_imaginary, WP.V5.Spectral.CriticalCountProof.huang_original_convolution_bounds, WP.V5.Spectral.huangPrimitiveOrbital_cutoff_mono, WP.V5.Spectral.CriticalCountProof.original_orbital_expansion_exists, WP.V5.Spectral.RecordsProof.split_orbital_expectation, WP.V5.Spectral.RecordsProof.integrated_pattern_above_support, WP.V5.Spectral.DirectLimitIdentification.short_cusp_polynomiality") (uses := "v5:def:huang-multiplier, v5:def:wp-random-surface")
%%%
source := { document := "paper-v5", spans := #[{ page := "172", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:def-huang-orbital", citation := "J.1 — Orbital functional and canonical coefficients", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 76, endLine := 123 } }] }
%%%

*J.1 — Orbital functional and canonical coefficients.*

Let $`H` be a bounded even Borel function supported in $`[-T,T]`. The
orbital functional is
$$`
 \mathcal O_H(X)=\sum_{\gamma\in\mathcal P_{\rm or}(X)}\sum_{\nu\ge1}
 \frac{\ell_\gamma H(\nu\ell_\gamma)}{2\sinh(\nu\ell_\gamma/2)},
`
where $`\mathcal P_{\rm or}(X)` is the set of primitive oriented closed
geodesics, both orientations are counted, and all repetitions $`\nu\ge1`
occur \[HuangGap, (3.1)\]; it is the functional $`\mathcal O_{F_s}(H)`
of (source eq:critical-orbital-identity) evaluated on $`X`. The leading
functional is
$`\Omega(H)=\int_0^\infty\sum_{\nu\ge1}\frac{2\sinh^2(\ell/2)}{\sinh(\nu\ell/2)}
H(\nu\ell)\,d\ell` \[HuangGap, (3.20)\]. By
\[HuangGap, Theorems 3.5 and 4.8\] there are linear functionals
$`\kappa_{j,n}`, $`j\ge1`, on such tests, independent of $`g`, of the
truncation order $`R` and of the support cutoff $`T`, such that
$`\mathbb E_{g,n}\mathcal O_H=\Omega(H)+\sum_{j=1}^Rg^{-j}\kappa_{j,n}(H)
+(\text{remainder})` under Huang's genus thresholds;
(source eq:critical-orbital-remainder) asserts the same expansion, with
the same $`\kappa_{j,n}`, on the present envelope. By
\[HuangGap, Proposition 3.8\],
$$`
 \kappa_{1,n}=\Lambda_0+n\Lambda_1+\binom n2\Lambda_2
`
with linear functionals $`\Lambda_i` independent of $`n`; $`\Lambda_2` is
the functional (source eq:critical-orbital-identity). For a polynomial
$`p(x)=\sum_{t\ge1}a_tx^t` put
$$`
\begin{gathered}
 H_p=\sum_{t\ge1}a_th^{*t},\qquad
 \mathcal O_X(p)=\mathcal O_{H_p}(X),\qquad
 \omega_{1,n}(p)=\omega_1(p)=\Omega(H_p),\\
 \omega_{j,n}(p)=\kappa_{j-1,n}(H_p)\quad(j\ge2),\qquad
 W_i(p)=\Lambda_i(H_p)\quad(0\le i\le2),
\end{gathered}
`
so that $`\widehat{H_p}=p\circ f`, $`\operatorname{supp}H_p\subset[-LQ,LQ]`
when $`\deg p\le Q`, $`\|h^{*t}\|_\infty\le\|h\|_\infty`, and
(source rev:eq-huang-quadratic) reads
$$`
 \omega_{2,n}=W_0+nW_1+\binom n2W_2 .
`
These are \[HuangGap, (3.43), (3.56) and (6.55)\]. The leading
coefficient $`\omega_1` does not depend on $`n`
\[HuangGap, Proposition 5.1\].

*Parameters and scope.* All variables,ranges,integer constraints,length normalizations,and uniformity conditions are exactly those in statementTex;no extra assumptions are introduced.

*Formalization boundary.* The orbital sum includes all positive repetitions. Split the test at absolute length one. The short contribution agrees with the simple integral after averaging. The long contribution admits a bound for each filling curve. The cutoff on the carrier pattern is an integral identity on the original WP measure.

Background links: {bpref "v5:ext:huang-canonical-coefficients"}[v5:ext:huang-canonical-coefficients].
:::

:::proof "v5:rev:def-huang-orbital"

Definition/notation only;embedded existence or spectral identities are separately recorded as result inputs.

:::

:::definition "v5:rev:def-huang-carriers" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Stage1.NonsimpleArea.original_nonsimple_carrier_type_eq_record, WP.V5.Stage1.NonsimpleArea.original_nonsimple_carrier_geometry, WP.V5.Stage1.NonsimpleArea.original_nonsimple_carrier_slots, WP.V5.Spectral.CarrierPattern, WP.V5.Spectral.ComplementaryAllocation, WP.V5.Spectral.huang_classical_pattern_count, WP.V5.Spectral.complementaryVolumeTail, WP.V5.Spectral.complementaryBoundaryTail, WP.V5.Spectral.orderedSeparatingTail, WP.V5.Spectral.RetainedProof.record_shift_outside_identity, WP.V5.Spectral.RetainedProof.retained_record_card_exact_deficit") (uses := "v5:def:stable, v5:def:wp-volume")
%%%
source := { document := "paper-v5", spans := #[{ page := "172", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:def-huang-carriers", citation := "J.2 — Carriers, patterns, tails and records", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 125, endLine := 206 } }] }
%%%

*J.2 — Carriers, patterns, tails and records.*

(i) Carriers. The normalized carrier $`Y` of a nonsimple primitive
geodesic $`\gamma` on $`X` is the subsurface filled by $`\gamma`: thicken
the geodesic graph, fill disks, complete peripheral punctured disks to the
inherited cusps, and tighten the remaining boundary curves to geodesics,
keeping two boundary slots when two of them tighten to the same ambient
geodesic \[HuangGap, Section 3.3\]. Its type $`(h_0,a_0,k)` records
the genus, the number of inherited cusps and the number $`k\ge1` of
positive boundary slots; its complexity is $`m=2h_0+a_0+k-2\ge1`. By
\[HuangGap, Lemma 3.3\], $`\Lambda:=\ell(\partial Y)\le2\ell_\gamma`
and $`\ell_\gamma\ge\pi m/2`. A carrier without stable complementary
component has $`m=2g+n-2`, hence $`\ell_\gamma\ge\pi(g-1+n/2)`
\[HuangGap, (3.38)\].

(ii) Patterns and complementary data. A gluing pattern $`P` on
the $`k` slots consists of a matching of $`2\varsigma` slots into pairs,
glued to one another, and a partition of the remaining slots into
$`b\ge1` nonempty blocks $`I_1,\dots,I_b`, the block $`I_i` being attached
to the $`i`th complementary component; $`k_i=|I_i|`. The number of
patterns is at most $`(4t)^{4t}` whenever $`k\le t+1`. Complementary data
are integers $`(g_i,a_i)_{i\le b}` with
$$`
 \sum_ia_i=n-a_0,\qquad \sum_ig_i=g-h_0-k+\varsigma+b,\qquad
 c_i=2g_i+a_i+k_i-2\ge1 .
`
We write $`R_i=c_i-1`, so that $`\sum_iR_i=N-d` with $`d=m+b-1`, and
define the deficit
$$`
 \mathfrak d=N-\max_iR_i\ \ge\ d\ \ge\ m,
`
the loss of factorial index on passing to a largest complementary
component \[HuangGap, (2.5)--(2.6), (2.11)\]. The labeled weight and
the complementary tail of order $`R` are
$$`
 W=\frac{n!}{a_0!\prod_ia_i!}
   \frac{V_{h_0,a_0+k}\prod_iV_{g_i,a_i+k_i}}{V_{g,n}},\qquad
 \mathcal T^{h_0,a_0,k}_{g,n}(R)=\sum_P\ \sum_{\mathfrak d\ge R+1}W
`
\[HuangGap, (2.7)\]. For a fixed pattern the boundary version assigns
a length $`y_e\ge0` to each of the $`e_P=k-\varsigma` actual edges,
induces slot lengths $`x_j` (paired slots share one length), replaces the
numerator volumes by boundary volumes with these slot lengths and zero
cusp lengths, and multiplies by the Jacobian $`J_P=\prod_ey_e`; then
$`\Lambda=\sum_{j=1}^kx_j`.

(iii) Separating tail. For a simple separating cut with $`a_0`
cusps and genus $`i` on a distinguished side put $`c_1=2i+a_0-1`,
$`c_2=2(g-i)+n-a_0-1` and $`\mathfrak d=\min(c_1,c_2)`. Then
$$`
 \mathcal S^{\ge r}_{g,n}(x)=\sum_{\mathfrak d\ge r}\binom n{a_0}
 \frac{V_{i,a_0+1}(\mathbf 0_{a_0},x)\,V_{g-i,n-a_0+1}(\mathbf 0_{n-a_0},x)}
      {V_{g,n}}
`
is the ordered separating kernel restricted to deficit at least $`r`
\[HuangGap, (3.3), (3.9), (3.13)\].

(iv) Records. A retained record of a pattern consists of a
distinguished block $`*` and stable data $`(g_i,a_i)_{i\ne*}`; the
component attached to $`I_*` is reconstructed from the ambient genus. For
a record put
$$`
\begin{gathered}
 \mathfrak d=m+\sum_{i\ne*}c_i,\qquad
 A_{\rm out}=a_0+\sum_{i\ne*}a_i,\qquad
 H_0=h_0+k-\varsigma-b+\sum_{i\ne*}g_i,\\
 k_*=|I_*|,\qquad
 p=n-A_{\rm out}+k_*,\qquad
 X_*=\sum_{j\in I_*}x_j .
\end{gathered}
`
Thus $`A_{\rm out}` is the number of cusps outside the large component,
$`H_0` its genus shift, $`p` its number of marked ends, $`k_*` its number of
gluing boundaries and $`X_*` their total length. One has
$`2H_0+A_{\rm out}-k_*=\mathfrak d`, $`A_{\rm out}\le\mathfrak d+1`,
$`p\ge k_*\ge1`, the large component has genus $`g-H_0` and factorial
index $`N-\mathfrak d`, and there are at most $`b(\mathfrak d+3)^{2(b-1)}`
records of deficit $`\mathfrak d` \[HuangGap, (2.40)--(2.42)\]. For a
truncation order $`R\ge\mathfrak d`, $`J_{\rm loc}=R-\mathfrak d` denotes
the order through which the shifted volume ratio of the large component
is expanded.

*Parameters and scope.* All variables,ranges,integer constraints,length normalizations,and uniformity conditions are exactly those in statementTex;no extra assumptions are introduced.

*Formalization boundary.* The original register links the definition to the listed declarations. Applications must identify the realization and its normalization. The initial proof depended on unproved inputs. The actual normalized minimal carrier and the same actual star-cut record component have the same physical open image and equal genus, actual cusps, and labeled boundary slot counts. The exact physical slot bijection preserves every half-side projection, length and total perimeter. The regular original carrier geometry uses the registered classical geometric inputs.

Background links: {bpref "v5:ext:huang-normalized-carrier"}[v5:ext:huang-normalized-carrier].
:::

:::proof "v5:rev:def-huang-carriers"

Definition/notation only;embedded existence or spectral identities are separately recorded as result inputs.

:::

:::definition "v5:def:huang-positive-trace" (parent := "paper_definitions") (tags := "paper-definition,v5") (priority := "high") (lean := "WP.V5.Spectral.HuangContinuous.laplaceParameter_of_le, WP.V5.Spectral.HuangContinuous.laplaceParameter_of_ge, WP.V5.AmbientSpectral.actualHuangBumpOperator_positive, WP.V5.AmbientSpectral.actualHuangPolynomial_constant, WP.V5.AmbientSpectral.actual_truncation_constant_projection_operator, WP.V5.Spectral.DetectorProof.truncationHeight, WP.V5.Spectral.DetectorProof.realPolynomialNorm, WP.V5.Spectral.huangPolynomialNorm, WP.V5.Spectral.DetectorProof.parabolicTerm, WP.V5.Spectral.ActualTraceDeterministic.realSpectralIdentityTerm, WP.V5.AmbientSpectral.actual_original_compressed_polynomial_trace") (uses := "v5:def:huang-multiplier, v5:ext:finite-area-laplacian, v5:rev:def-huang-orbital")
%%%
source := { document := "paper-v5", spans := #[{ page := "176", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Compressed multiplier trace notation", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 423, endLine := 450 } }] }
%%%

*Unnumbered — Compressed multiplier trace notation.*

Fix the admissible multiplier $`(h,f,L)` and write $`a_0=f(i/2)`. On a complete connected finite-area hyperbolic surface $`X` with cusps and no orbifold points, use its nonnegative self-adjoint Laplace–Beltrami operator $`\Delta_X`. Define the spectral parameter by $`r(\lambda)=\sqrt{\lambda-1/4}` for $`\lambda\ge1/4` and $`r(\lambda)=i\sqrt{1/4-\lambda}` for $`0\le\lambda<1/4`, and let $`A_X` be the spectral multiplier $`f(r(\lambda))`.

For an integer $`Q\ge1`, put $`Y_Q=3e^{LQ}`, let $`\chi_Q` be multiplication by the indicator of the complement of the width-one cusp tails above that height, and let $`P_0` project onto constants. For $`p=x\widetilde p` real with $`p(0)=0` and $`\deg p\le Q`, put $`N_*(p)=\|\widetilde p\|_{[0,a_0]}` and $`N_{\mathbb R}(p)=\|\widetilde p\|_{[0,1]}`. The notation $`\tau_{X,Q}(p)=\operatorname{Tr}(\chi_Qp(A_X)\chi_Q)` denotes the compression's trace when it is trace class.

With $`H_p` from the polynomial orbital-test definition, the identity and parabolic terms are defined by

$$`\mathcal I(p)=\frac1{4\pi}\int_{\mathbb R}r\tanh(\pi r)p(f(r))\,dr,\qquad \mathcal P_Y(p)=2\int_0^{LQ}K_{H_p}(\varrho)\cosh(\varrho/2)\mathsf H_{\lfloor2Y\sinh(\varrho/2)\rfloor}\,d\varrho.`

Here $`K_H(\varrho)=-(\sqrt2\pi)^{-1}\int_{\varrho}^{\infty}H'(u)(\cosh u-\cosh\varrho)^{-1/2}\,du` is the Abel kernel and $`\mathsf H_m=\sum_{k=1}^{m}1/k`, with $`\mathsf H_0=0`. The trace-class, positivity, exact trace identity and bounds are the separately stated classical results.

*Parameters and scope.* One fixed admissible multiplier and actual complete connected finite-area cusped surface $`X`; integers $`Q\ge1`; real $`p=x\widetilde p` of degree at most $`Q`; the actual width-one cusp coordinates, hyperbolic area and $`L^2` spectral calculus. For each indicated $`X,Q,p`, these formulas fix notation. Trace class and all trace identities are assertions of the independent Huang input, not defining hypotheses or freely supplied fields.

*Formalization boundary.* The original register links the definition to the listed declarations. Applications must identify the realization and its normalization. The initial proof depended on unproved inputs. The original spectral parameter and positive bounded multiplier are realized on the same closed native Laplacian. The exact width-one cutoff, constant projection, two quotient-polynomial norms, real-axis identity and parabolic terms are defined on the same original surface. The printed compressed trace is identified with the original geometric diagonal by the registered ordinary normalized Bruin expansion and coefficient calculus. Those ordinary explicit inputs and the ordinary native operator prerequisites remain visible.
:::

:::proof "v5:def:huang-positive-trace"

Notation only. The compression and its formal trace notation are specified independently of the trace-class and exact-identity theorem; the theorem supplies their applicability.

:::

:::proposition "v5:eq:critical-tail-domain" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.CriticalMovingNumerics.critical_tail_domain_proved, WP.V5.Task2.CriticalReviewFixes.critical_tail_domain_separating")
%%%
source := { document := "paper-v5", spans := #[{ page := "178", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:critical-tail-domain", citation := "J.29 — Critical envelope verifies the raw-tail domain", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 669, endLine := 685 } }] }
%%%

*J.29 — Critical envelope verifies the raw-tail domain.*

condition. Use the
notation of Lemma (source rev:lem-huang-tail-skeleton): put
$`N=2g+n-3`, $`r=R+1`, $`t=R+m+1`, $`D=\max(m,r)`, and
$`J=\lfloor N/(64\mathsf s)\rfloor`. Choose initially
$$`
 0<\theta<\min\{1/4,1/(512M^2)\}.
`
For $`1\le t\le g^\theta`, uniformly at sufficiently large $`g`,
$$`
 g\ge128t\mathsf s,\quad g\le N\le3g,\quad N-D+1\ge g,
 \quad J\ge t,\quad N/(128\mathsf s)\le J\le N/2 .
`
Indeed $`g\ge128t\mathsf s` follows from $`g^{1/2-\theta}\ge128M`;
$`g\le N\le3g` from $`g\ge3` and $`n\le g+3`; $`N-D+1\ge g` from
$`D\le t\le g^\theta\le g-2`; and $`N\ge g\ge128t\mathsf s` gives
$`N/(64\mathsf s)\ge2t`, hence $`J\ge N/(128\mathsf s)\ge t`. Thus
(source rev:eq-huang-tail-hypotheses) holds. The inverse volume lower

*Parameters and scope.* 0<theta<min(1/4,1/(512M^2)), s<=M sqrt(g), 1<=t<=g^theta; N=2g+n-3, D<=t,J=floor(N/(64s)); eventually uniformly.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The literal floor inequalities hold uniformly eventually over all carrier orders and cusp count parameters in the critical envelope. The independently verified separating domain includes r=1.
:::

:::proof "v5:eq:critical-tail-domain"

Each domain inequality follows from g^(1/2-theta)>=128M and D<=g^theta<=g-2; floor loss is bounded because N/(64s)>=2t.

:::

:::proposition "v5:rev:eq-critical-envelope-loss" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.original_critical_volume_envelope_J30, WP.V5.Spectral.original_critical_largest_complement")
%%%
source := { document := "paper-v5", spans := #[{ page := "178", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:eq-critical-envelope-loss", citation := "J.30 — Bounded ambient WP denominator loss", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 685, endLine := 701 } }] }
%%%

*J.30 — Bounded ambient WP denominator loss.*

(source rev:eq-huang-tail-hypotheses) holds. The inverse volume lower
bound in (source rev:eq-huang-envelope) loses at most a bounded factor on
the envelope: since $`n(n+1)\le\mathsf s^2\le M^2g`,
$$`
 V_{g,n}\ge\beta_{\rm v}A_0^N\frac{N!}{\sqrt g}
   \exp\Bigl(-\frac{\kappa_{\rm v}n(n+1)}{2g}\Bigr)
 \ge e^{-\kappa_{\rm v}M^2/2}\,\beta_{\rm v}A_0^N\frac{N!}{\sqrt g},
`
so Lemma (source rev:lem-huang-tail-skeleton) applies with
$`\Theta=e^{\kappa_{\rm v}M^2/2}`. Its factorial envelope therefore
remains valid with prefactor
$$`
 P_{b,M}=e^{\kappa_{\rm v}M^2/2}B^{b+2}\sqrt b\,(m-1)!.
`
Here $`b` is the number of complementary components. The largest
complementary complexity is at least $`g/b`, by the same Euler identity;
the terminal types $`(0,3)` and $`(1,1)` are included in the envelope.

*Parameters and scope.* Fixed M; all s=n+1<=M sqrt(g); constants beta\_v,kappa\_v,A0 are those of Huang envelope.

*Formalization boundary.* The source and declaration links were checked. Full verification of the registered proofs and their geometric or analytic inputs is pending. The same all-genus actual volume envelope has the exact loss exp(−κ\_v M²/2), including n=0 and the terminal types. The actual largest complementary component has complexity at least g/b by the same Euler sum.
:::

:::proof "v5:rev:eq-critical-envelope-loss" (uses := "v5:rev:lem-huang-envelope")

n(n+1)<=s^2<=M^2g replaces Huang exp(-1/2) by exp(-kappa\_v M^2/2).

:::

:::proposition "v5:eq:critical-near-tail" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.original_critical_pattern_tails_J31_J32, WP.V5.Spectral.RawFollowup.deficit_allocation_count_exact, WP.V5.Spectral.RawFollowup.near_scalar_step_exact, WP.V5.Spectral.RawFollowup.near_ratio_lt_half")
%%%
source := { document := "paper-v5", spans := #[{ page := "179", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:critical-near-tail", citation := "J.31 — Near-sector geometric tail on the critical envelope", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 703, endLine := 715 } }] }
%%%

*J.31 — Near-sector geometric tail on the critical envelope.*

Near and deep sectors.
The exact cusp budget is $`A_{\rm out}\le\mathfrak d+1`, and the number
of fixed-deficit allocations is at most
$`b(\mathfrak d+3)^{2(b-1)}` (Lemma (source rev:lem-huang-tail-skeleton)(ii)).
Neither statement changes with the genus
threshold. In the near sector, the successive ratio up to $`J` is at
most $`e^2/63<1/2` by (source eq:critical-tail-domain)
(Lemma (source rev:lem-huang-tail-skeleton)(iii)). Summing gives
$$`
 2P_{b,M}b(D+3)^{2b}D!g^{-D}\mathsf s^{D+1}
 \le2P_{b,M}b(D+3)^{2b}D!g^{-r}\mathsf s^{r+1},
`
where the inequality uses $`D\ge r` and $`\mathsf s/g\le1`.

*Parameters and scope.* D=max(m,R+1), r=R+1, t=R+m+1, b exterior blocks; all domain conditions above.

*Formalization boundary.* The source and declaration links were checked. Full verification of the registered proofs and their geometric or analytic inputs is pending. Each actual pattern has the exact P\_\{b,M\} and fixed-deficit majorant b(d+3)^\{2(b−1)\}. The successive ratio is at most exp(2)/63, below one half. The actual finite sum keeps the exact D leading prefactor and the original r rescaling.
:::

:::proof "v5:eq:critical-near-tail" (uses := "v5:eq:critical-tail-domain, v5:rev:eq-critical-envelope-loss, v5:rev:lem-huang-tail-skeleton")

Use raw successive ratio e^2/63<1/2 and initial factorial bound; D>=r and s/g<=1 reduce g^-D s^(D+1) to g^-r s^(r+1).

:::

:::proposition "v5:eq:critical-deep-tail" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.original_critical_pattern_tails_J31_J32")
%%%
source := { document := "paper-v5", spans := #[{ page := "179", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:critical-deep-tail", citation := "J.32 — Unabsorbed critical deep-sector factorial tail", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 716, endLine := 723 } }] }
%%%

*J.32 — Unabsorbed critical deep-sector factorial tail.*

For $`b=1` this includes every allocation. For $`b\ge2`, the capped
factorial inequality and multinomial sum of
Lemma (source rev:lem-huang-tail-skeleton)(iv), before Huang's final
absorption step, give the deep-sector bound
$$`
 P_{b,M}(b+1)^n(N+1)^{2b}
               \exp\{-N\log(64\mathsf s)/(128\mathsf s)\}.
`

*Parameters and scope.* b>=2; P\_b,M=exp(kappa\_v M^2/2) B^(b+2) sqrt(b)(m-1)!; b=1 sector empty.

*Formalization boundary.* The source and declaration links were checked. Full verification of the registered proofs and their geometric or analytic inputs is pending. For each actual pattern the full deep sum keeps the exact P\_\{b,M\}(b+1)^n(N+1)^\{2b\} prefactor and exponential cutoff. It is exactly zero when b=1.
:::

:::proof "v5:eq:critical-deep-tail" (uses := "v5:eq:critical-tail-domain, v5:rev:eq-critical-envelope-loss, v5:rev:lem-huang-tail-skeleton")

Apply capped-factorial majorization and full multinomial cusp sum from the raw tail skeleton without its quadratic-threshold absorption.

:::

:::proposition "v5:rev:eq-critical-deep-chain" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Stage1.CriticalMovingNumerics.critical_deep_chain_proved")
%%%
source := { document := "paper-v5", spans := #[{ page := "179", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:eq-critical-deep-chain", citation := "J.33 — Deep exponent before uniform absorption", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 724, endLine := 734 } }] }
%%%

*J.33 — Deep exponent before uniform absorption.*

Replacing the absorption step.
Write $`L_{\mathsf s}=\log(64\mathsf s)`
and $`F_t(g)=4t\log g+\mathsf s\log(2t)+3t\log4`. By
Lemma (source rev:lem-huang-tail-skeleton)(iv)--(v) and $`N\ge g`,
$$`
 g^{r}\,P_{b,M}(b+1)^n(N+1)^{2b}\binom NJ^{-1}
 \le P_{b,M}\exp\Bigl\{F_t(g)-\frac{NL_{\mathsf s}}{128\mathsf s}\Bigr\}
 \le P_{b,M}\exp\Bigl\{F_t(g)-\frac{gL_{\mathsf s}}{128\mathsf s}\Bigr\},
`
so the deep sector is at most $`P_{b,M}g^{-r}` as soon as
$`F_t(g)<gL_{\mathsf s}/(128\mathsf s)`. Uniformly on the envelope

*Parameters and scope.* F\_t(g)=4t log g+s log(2t)+3t log4, L\_s=log(64s), r=R+1.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. The exact binomial expression and the two original exponential upper bounds have the same nonnegative prefactor P\_\{b,M\}. The proof uses the original real-floor cutoff and factorial index.
:::

:::proof "v5:rev:eq-critical-deep-chain" (uses := "v5:eq:critical-deep-tail, v5:rev:lem-huang-tail-skeleton")

Multiply the unabsorbed deep tail by g^r and bound allocation factors by exp(F\_t); N>=g supplies the second inequality.

:::

:::proposition "v5:rev:eq-critical-deep-check" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Task2.CriticalMoving.critical_deep_check, WP.V5.Task2.CriticalReviewFixes.critical_deep_check_full, WP.V5.CriticalDeepCheck.first_envelope_bigO, WP.V5.CriticalDeepCheck.second_limit_constant_small")
%%%
source := { document := "paper-v5", spans := #[{ page := "179", pdf := some { path := "source/paper-v5.pdf" }, anchor := "rev:eq-critical-deep-check", citation := "J.34 — Uniform critical deep-exponent absorption", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 733, endLine := 753 } }] }
%%%

*J.34 — Uniform critical deep-exponent absorption.*

so the deep sector is at most $`P_{b,M}g^{-r}` as soon as
$`F_t(g)<gL_{\mathsf s}/(128\mathsf s)`. Uniformly on the envelope
$`1\le t\le g^\theta`, $`1\le\mathsf s\le M\sqrt g`,
$$`
\begin{aligned}
 \frac{\mathsf sF_t(g)}{gL_{\mathsf s}}
 &=\frac{\mathsf s(4t\log g+3t\log4)}{gL_{\mathsf s}}
   +\frac{\mathsf s^2\log(2t)}{gL_{\mathsf s}},\\
 \frac{\mathsf s(4t\log g+3t\log4)}{gL_{\mathsf s}}
 &\le\frac{M\sqrt g\,g^{\theta}(4\log g+3\log4)}{g\log64}
   =O\bigl(g^{\theta-1/2}\log g\bigr)=o(1),\\
 \frac{\mathsf s^2\log(2t)}{gL_{\mathsf s}}
 &\le\frac{M^2(\theta\log g+\log2)}{\log(64M\sqrt g)}
   =2M^2\theta+o(1)<\frac1{256}+o(1).
\end{aligned}
`
For the last inequality, use the monotonicity of $`x^2/\log(64x)` for
$`x\ge1` to replace $`\mathsf s` by $`M\sqrt g`, and $`\log(2t)\le\theta\log g+\log2`.
Thus eventually $`\mathsf sF_t(g)/(gL_{\mathsf s})<1/128`, that is,
$`F_t(g)<gL_{\mathsf s}/(128\mathsf s)`, and
(source eq:critical-deep-tail) is at most

*Parameters and scope.* For fixed M>=1 and theta<min(1/4,1/(512M^2)); eventually uniformly 1<=s<=M sqrt(g),1<=t<=g^theta.

*Formalization boundary.* Task2: the complete statement is associated with checked Lean declarations. The recorded declarations have no sorryAx in their Lean axiom closure. Explicit hypotheses and concrete realization are audited separately. Complete scalar J.34: exact two-summand identity and separate bounds, the displayed first-envelope Big-O rate, both limits, the strict2M²θ<1/256 bound and one eventual threshold for all admissible s/t. The original weaker and stronger public types are unchanged and now proved. Geometric tail summation and the independent separating-tail domain are separate obligations.
:::

:::proof "v5:rev:eq-critical-deep-check" (uses := "v5:aux:critical-deep-absorption")

Split s F\_t/(g L\_s). First term is O(g^(theta-1/2)log g); second <=2M^2theta+o(1)<1/256+o(1), using monotonicity of x^2/log(64x). Thus the sum<1/128.

:::

:::proposition "v5:eq:critical-graded-tail" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.critical_complementary_volume_tail, WP.V5.Spectral.critical_complementary_boundary_tail")
%%%
source := { document := "paper-v5", spans := #[{ page := "179", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:critical-graded-tail", citation := "J.35 — Critical carrier tail with exact cusp grading", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 754, endLine := 764 } }] }
%%%

*J.35 — Critical carrier tail with exact cusp grading.*

$`P_{b,M}g^{-r}`. Summing the at most $`(4t)^{4t}` patterns with
(source eq:critical-near-tail), and using
Lemma (source rev:lem-huang-tail-skeleton)(vi), gives the graded tail
$$`
 \mathcal T_{g,n}^{h_0,a_0,k}(R)
       \le g^{-R-1}\mathsf s^{R+2}(C_Mt)^{C_Mt}.
`
The boundary version has the same extra factor
$`(1+\Lambda)^k e^\Lambda` as in Huang's lemma, since that factor
comes from the numerator boundary estimate
(Lemma (source rev:lem-huang-tail-skeleton)(vii)).

*Parameters and scope.* Same critical envelope and t=R+m+1<=g^theta; sum all patterns and allocations with deficit>=R+1; boundary version multiplies by (1+Lambda)^k exp Lambda.

*Formalization boundary.* At revision b150dae55b the registered proofs and types passed the joint dependency check with standard axioms only. Explicit hypotheses and their realizations are reviewed separately. The actual graded complementary tail is verified with the uniform critical range for every stable carrier type and original boundary vector, including the boundary factor (1+Lambda)^k exp(Lambda) and the original degree/cusp losses.
:::

:::proof "v5:eq:critical-graded-tail" (uses := "v5:eq:critical-near-tail, v5:rev:eq-critical-deep-chain, v5:rev:eq-critical-deep-check, v5:rev:lem-huang-tail-skeleton")

Add near and absorbed deep sectors, sum <=(4t)^(4t) patterns; absorb polynomial/factorial factors into (C\_M t)^(C\_M t).

:::

:::proposition "v5:eq:critical-separating-tail" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.original_critical_separating_tails_J36")
%%%
source := { document := "paper-v5", spans := #[{ page := "179", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:critical-separating-tail", citation := "J.36 — Critical ordered separating tail", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 766, endLine := 781 } }] }
%%%

*J.36 — Critical ordered separating tail.*

The separating kernel.
For the ordered separating kernel, repeat the split with $`t=r\ge1`,
using the separating part of Lemma (source rev:lem-huang-tail-skeleton)
with $`\Theta=e^{\kappa_{\rm v}M^2/2}` and $`B_M=Be^{\kappa_{\rm v}M^2/2}`.
The near sector is at most $`12B_Mr!g^{-r}\mathsf s^{r+1}`, and the deep
sector before absorption is
$`B_M(g+1)2^n\exp\{-N\log(64\mathsf s)/(128\mathsf s)\}`.
The logarithm of $`g^r(g+1)2^n` is bounded by $`F_r(g)`.
The same comparison (source rev:eq-critical-deep-check), including $`r=1`,
gives
$$`
 \mathcal S_{g,n}^{\ge r}(x)
       \le g^{-r}\mathsf s^{r+1}(C_Mr)^{C_Mr}e^x.
`
The original allocation sums include the central tie and empty sums,
so no endpoint configuration is discarded.

*Parameters and scope.* r>=1, r<=g^theta, s<=M sqrt(g), x>=0; all ordered placements, central tie, empty sums retained.

*Formalization boundary.* At revision b150dae55b the registered proofs and types passed the joint dependency check with standard axioms only. Explicit hypotheses and their realizations are reviewed separately. The exact ordered separating near and deep sectors retain their original constants, outlying exponential, full boundary factor and final bound. The source allocation includes central ties and empty cusp allocations and r=1.
:::

:::proof "v5:eq:critical-separating-tail" (uses := "v5:eq:critical-tail-domain, v5:rev:eq-critical-deep-check, v5:rev:eq-critical-envelope-loss, v5:rev:lem-huang-tail-skeleton")

Apply separating raw near/deep estimates; the same critical absorption with t=r closes the deep term, boundary lengths cost exp x.

:::

:::lemma_ "v5:claim:critical-kernel-error" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.RetainedProof.critical_kernel_complete, WP.V5.Spectral.RetainedProof.joint_critical_kernel_complete")
%%%
source := { document := "paper-v5", spans := #[{ page := "180", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Retained critical kernels keep their canonical coefficients", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 796, endLine := 842 } }] }
%%%

*Unnumbered — Retained critical kernels keep their canonical coefficients.*

Linear thresholds.
The graded boundary and shifted-volume estimates of
Lemma (source rev:lem-huang-records)(a) require only $`g\ge[Ct]^C\mathsf s`.
Decrease $`\theta` so that $`C\theta<1/2` for each of their finitely many
fixed constants; then
$$`
 [Ct]^C\mathsf s\le C^Cg^{C\theta}M\sqrt g=o(g)
 \qquad(t\le g^\theta,\ \mathsf s\le M\sqrt g),
`
so these requirements, including fixed multiples of
$`t`, hold uniformly on $`t\le g^\theta`, $`\mathsf s\le M\sqrt g`.
Retained records.
For a retained carrier record of deficit $`\mathfrak d\le R`, its exact
identities (source rev:eq-huang-record) and
Lemma (source rev:lem-huang-records)(c) give
$$`
 H_0\le t,\qquad p=n-A_{\rm out}+k_*\ge k_*\ge1,
 \qquad J_{\rm loc}=R-\mathfrak d,
 \qquad A_{\rm out}+J_{\rm loc}+1\le R+2 .
`
The small-volume prefactor is bounded by
$`\mathsf s^{A_{\rm out}}[C(\mathfrak d+1)]^{C(\mathfrak d+1)}
 (1+\Lambda)^k e^{\Lambda-X_*/2}` by
(source rev:eq-huang-record-prefactor), without a genus condition.
Multiplication by the local shifted-volume error
(source rev:eq-huang-shifted) therefore has cusp
power at most $`\mathsf s^{R+2}`, length power at most $`2t` and exponential
$`e^\Lambda`. There are at most $`b(\mathfrak d+3)^{2(b-1)}` records.
Together with (source eq:critical-graded-tail), this proves the same
graded carrier error as \[HuangGap, Proposition 4.7\], on the new
envelope:
$$`
 \Bigl|F^{h_0,a_0,k;P}_{g,n}(\mathbf y)
  -\sum_{j=1}^Rg^{-j}\mathcal F^{h_0,a_0,k;P}_{j,n}(\mathbf y)\Bigr|
 \le g^{-R-1}\mathsf s^{R+2}(C_Mt)^{C_Mt}(1+\Lambda)^{2t}e^{\Lambda}.
`
For a nonseparating kernel, the scalar handle-ratio expansion
times the two-boundary expansion has the smaller cusp power $`\mathsf s^{R+1}`.
For a separating kernel, the retained endpoints use the same shifted
estimate and the omitted ones use (source eq:critical-separating-tail).

The inequalities $`N>2R` and $`g>H_0`, which hold since $`R,H_0\le t\le g^\theta`,
justify reconstruction of retained
records. Unavailable cusp allocations are omitted before evaluating a
volume. When $`R=0` or $`m>R`, apply the tail estimate directly rather
than a negative-order shifted expansion. The canonical finite sums
are consequently unchanged; this argument does not interpolate in $`n`.

*Parameters and scope.* Same critical envelope,t<=g^theta with theta small for each finitely many source exponents; per-pattern error g^(-R-1)s^(R+2)(C\_Mt)^(C\_Mt)(1+Lambda)^(2t)e^Lambda.

*Formalization boundary.* The critical kernel has a uniform positive degree exponent for each fixed critical window. Its integer threshold satisfies the strict upper bound used by the polynomial estimates.
:::

:::proof "v5:claim:critical-kernel-error" (uses := "v5:eq:critical-graded-tail, v5:eq:critical-separating-tail, v5:rev:lem-huang-records")

Linear shifted-volume thresholds are o(g). Exact A\_out+Jloc+1<=R+2 supplies grading; add omitted tail and sum records. R=0 or m>R uses whole tail, no negative-order expansion or cusp interpolation.

:::

:::proposition "v5:eq:critical-monomial-error" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.NormalSourceMean.original_critical_monomial_and_first_moment_J37, WP.V5.GenuineChildCut.actual_critical_monomial_at_support, WP.V5.GenuineChildCut.actual_critical_first_moment_at_support")
%%%
source := { document := "paper-v5", spans := #[{ page := "180", pdf := some { path := "source/paper-v5.pdf" }, anchor := "eq:critical-monomial-error", citation := "J.37 — Critical monomial expansion and base first-moment hypothesis", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 886, endLine := 903 } }] }
%%%

*J.37 — Critical monomial expansion and base first-moment hypothesis.*

Monomial tests.
Apply (source eq:critical-orbital-remainder) to $`H=h^{*j}` with
$`1\le j<q`, $`R=q-2`, and $`T=jL`, where $`\operatorname{supp}h\subset[-L,L]`.
Its supremum is at most $`\|h\|_\infty`, and
$`\rho=q-1+\lceil jL\rceil\le(1+L)q`. For
$`q\le g^\theta/(2+L)`, division by $`g` gives
$$`
 \left|g^{-1}\mathbb E\mathcal O_X(x^j)
       -\sum_{i=1}^{q-1}g^{-i}\omega_{i,n}(x^j)\right|
       \le g^{-q}\mathsf s^q(C_{M,f}q)^{C_{M,f}q},
`
since $`(C_M\rho)^{C_M\rho}e^{3jL}\|h\|_\infty\le(C_{M,f}q)^{C_{M,f}q}`.
The base case $`q=2,j=1` gives
$`|\mathbb E\mathcal O_X(x)-\omega_1(x)|\le\mathsf s^2(2C_{M,f})^{2C_{M,f}}/g
\le M^2(2C_{M,f})^{2C_{M,f}}\le g` for large $`g`, so
Lemma (source rev:lem-huang-first-moment) bounds the first moment of the
positive truncated trace by $`D_f(g+nQ)` for every cutoff $`Q`; a
large-degree genus threshold is not required for this base-moment bound.

*Parameters and scope.* q>=2,1<=j<q, q<=g^theta/(2+L); s<=M sqrt(g); canonical coefficients unchanged.

*Formalization boundary.* The actual canonical coefficients give the normalized orbital remainder for 1 ≤ j < q on the stated support and genus range. The first-moment estimate uses the base case and holds uniformly over positive cutoffs.
:::

:::proof "v5:eq:critical-monomial-error" (uses := "v5:eq:critical-orbital-remainder")

Use R=q-2,H=h^\{\*j\},T=jL in the critical orbital remainder and divide by g; base q=2,j=1 gives |E O(x)-omega1(x)|<=g eventually.

:::

:::lemma_ "v5:claim:critical-envelope-first-moment" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.CriticalMeanProof.actual_critical_envelope_sharp_first_moment, WP.V5.Spectral.CriticalMeanProof.joint_actual_critical_envelope_sharp_first_moment")
%%%
source := { document := "paper-v5", spans := #[{ page := "181", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — New critical domain supplies the conditional trace first moment", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 886, endLine := 903 } }] }
%%%

*Unnumbered — New critical domain supplies the conditional trace first moment.*

Monomial tests.
Apply (source eq:critical-orbital-remainder) to $`H=h^{*j}` with
$`1\le j<q`, $`R=q-2`, and $`T=jL`, where $`\operatorname{supp}h\subset[-L,L]`.
Its supremum is at most $`\|h\|_\infty`, and
$`\rho=q-1+\lceil jL\rceil\le(1+L)q`. For
$`q\le g^\theta/(2+L)`, division by $`g` gives
$$`
 \left|g^{-1}\mathbb E\mathcal O_X(x^j)
       -\sum_{i=1}^{q-1}g^{-i}\omega_{i,n}(x^j)\right|
       \le g^{-q}\mathsf s^q(C_{M,f}q)^{C_{M,f}q},
`
since $`(C_M\rho)^{C_M\rho}e^{3jL}\|h\|_\infty\le(C_{M,f}q)^{C_{M,f}q}`.
The base case $`q=2,j=1` gives
$`|\mathbb E\mathcal O_X(x)-\omega_1(x)|\le\mathsf s^2(2C_{M,f})^{2C_{M,f}}/g
\le M^2(2C_{M,f})^{2C_{M,f}}\le g` for large $`g`, so
Lemma (source rev:lem-huang-first-moment) bounds the first moment of the
positive truncated trace by $`D_f(g+nQ)` for every cutoff $`Q`; a
large-degree genus threshold is not required for this base-moment bound.

*Parameters and scope.* For each fixed M and all sufficiently large g,n+1<=M sqrt(g), every Q>=1 has E tau\_X,Q(x)<=D\_f(g+nQ) and polynomial absolute integrability.

*Formalization boundary.* The monomial and polynomial estimates use actual WP trace integrals on the marked family. Constants are independent of genus, cusp count and polynomial after fixing the indicated parameters. The first moment keeps the dependence on degree and the full cusp range.
:::

:::proof "v5:claim:critical-envelope-first-moment" (uses := "v5:eq:critical-monomial-error, v5:rev:lem-huang-first-moment")

The new q=2 monomial base bounds |E O(x)-omega1(x)|<=C\_M s^2/g<=g; apply classical J.9. This is a new-domain application, unlike J.9 itself.

:::

:::lemma_ "v5:claim:critical-local-count" (parent := "paper_core") (tags := "paper-new,v5") (priority := "high") (lean := "WP.V5.Spectral.NormalSourceMean.critical_actual_expected_count_from_bordered_source, WP.V5.Spectral.NormalSourceMean.joint_critical_actual_expected_count_from_bordered_source")
%%%
source := { document := "paper-v5", spans := #[{ page := "181", pdf := some { path := "source/paper-v5.pdf" }, citation := "Unnumbered — Critical expected low-eigenvalue bound", text := some { path := "source/arxiv-v5/appH-critical-trace.tex", startLine := 937, endLine := 968 } }] }
%%%

*Unnumbered — Critical expected low-eigenvalue bound.*

Eigenvalue counts.
Finally apply the binomial detector, exact constant cancellation,
parabolic bound and retained-mass estimate of
Lemmas (source rev:lem-huang-trace), (source rev:lem-huang-retained-mass)
and (source rev:lem-huang-detector) at
$`Q=\lceil K_\varepsilon\log g\rceil` with
$`K_\varepsilon\ge\max\{3/\kappa_\varepsilon,2/L\}`. Taking expectations in
(source rev:eq-huang-trace-compressed) at $`p=p_Q`, using
(source rev:eq-huang-count-from-trace), the bounds
(source rev:eq-huang-deterministic) and $`|\mu_0(p_Q)|\le5N_{\mathbb R}(p_Q)`,
the detector norms (source rev:eq-huang-detector), the
degree-independent bound (source rev:eq-huang-degree-independent), and
the polynomial error (source eq:critical-polynomial-error) just
established at this $`Q`, we obtain, exactly as in
\[HuangGap, proof of Theorem 6.13, (6.74)\],
$$`
 \mathbb E N_X(1/4-\varepsilon)\le4\,\mathbb E\tau^\circ_{X,Q}(p_Q)\le
 C_{M,f,\varepsilon}\left\{
 (g+nQ^2)e^{-\kappa_\varepsilon Q}+\frac{\mathsf s^2}{g}
 +\frac{\mathsf s^3Q^{3D_0}}{g^2}+\frac{\mathsf s^2}{g}2^{-Q}
 +\frac{n}{\operatorname{area}(X)Y_Q}\right\}.
`
Here $`N_X(1/4-\varepsilon)=N_\varepsilon(X)` is the count of
Lemma (source rev:lem-huang-detector). The exponential term is
$`O(g^{-2}\log^2g)` by the choice of $`K_\varepsilon`, since $`n\le g` and
$`e^{-\kappa_\varepsilon Q}\le g^{-3}`; the third term divided by
$`\mathsf s^2/g` is $`O_M(Q^{3D_0}/\sqrt g)=o(1)`; and the truncation
height $`Y_Q=3e^{LQ}\ge3g^2` makes the last term $`O(g^{-2})`, because
$`\operatorname{area}(X)\ge2\pi n`. Thus all terms are
$`O_{M,f,\varepsilon}(\mathsf s^2/g)`.
This is the local expected-count estimate used to remove the
eigenfunction-mass weights in Proposition (source prop:critical-mean).

*Parameters and scope.* For each fixed M>=1,0<epsilon<1/4, there exist C\_M,f,epsilon,g0 such that all g>=g0,n+1<=M sqrt(g) satisfy E N\_X(1/4-epsilon)<=C (n+1)^2/g, all multiplicities including residual.

*Formalization boundary.* The expected number below a fixed distance from one quarter is bounded on the entire critical window. The marked bordered source and the spectral realization come from the same joint geometry.
:::

:::proof "v5:claim:critical-local-count" (uses := "v5:eq:critical-polynomial-error, v5:rev:lem-huang-detector, v5:rev:lem-huang-retained-mass, v5:rev:lem-huang-trace")

Use detector degree ceil(K\_epsilon log g), K>=max(3/kappa\_epsilon,2/L), exact constant cancellation, real-spectrum/parabolic errors, degree-independent quadratic coefficient and growing-degree polynomial error; all remaining terms are O(s^2/g).

:::
