import WPFormalization.External.PointMeasureDilationTopology
import WPFormalization.Probability.PoissonIntegralMomentsProducer
import WPFormalization.Critical.ClusterOverdispersion
import VersoBlueprint
import WPFormalization.Probability.MarkedFirstPointConvergence
import WPFormalization.Probability.MarkedPoissonFirstPointData
import WPFormalization.Probability.Laplace.PointMeasureConvergence
import WPFormalization.Probability.TwoColorRestrictionIndependence
import WPFormalization.Probability.PointMeasureCountConvergence
import WPFormalization.Probability.PointMeasureContinuityWindowBasis
import WPFormalization.Probability.PoissonLaplaceFunctional
import WPFormalization.External.PoissonLaplaceFunctional
import WPFormalization.Probability.AlmostSureContinuousMapping
import WPFormalization.External.PointProcessProbability
import WPFormalization.Probability.CompactVaguePairing

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "S2-PROBABILITY · Convergence of actual laws" =>

This project proves convergence criteria and constructs actual point-measure and Poisson
process infrastructure. Geometric processes on WP moduli remain separate obligations.

:::definition "s2:prob:law" (lean := "WP.Probability.LawConverges")
Convergence is the original bounded-continuous-test convergence of actual distributions,
including sequences whose underlying measurable spaces vary.
:::

:::theorem "s2:prob:ae-map-measures" (lean := "WP.Probability.probabilityMeasure_tendsto_map_of_ae_continuous") (uses := "s2:prob:law")
Portmanteau gives weak convergence of pushforward probability measures under a Borel map
continuous almost everywhere for the limiting measure.
:::

:::theorem "s2:prob:ae-map" (lean := "WP.Probability.almostSureContinuousMapping") (uses := "s2:prob:ae-map-measures")
The original AlmostSureContinuousMapping interface is proved without additional assumptions.
Passing to a common cofinal tail handles eventual probability and eventual AE measurability.
Both source spaces and the limit space retain their original universe parameters.
:::

:::theorem "s2:prob:positive" (lean := "WP.External.factorial_moments_poisson_positive") (uses := "s2:prob:law")
The exact positive-rate mixed-factorial-moment criterion follows from weighted Bonferroni
inversion, induction over coordinates, convergence of all point masses and the countable
discrete law criterion. The original eventual probability and AE measurability hypotheses
are retained, with arbitrary varying source spaces and finite dimension including zero.
:::

:::theorem "s2:prob:zero" (lean := "WP.External.factorial_moments_poisson_nonneg") (uses := "s2:prob:positive")
The original nonnegative-rate theorem uses the now-proved positive-rate criterion:
delete zero-rate coordinates using their first factorial moments and
Markov's inequality, apply the positive-rate criterion, and reinsert deterministic zeros.
The proof covers the empty vector, arbitrary finite dimension and the original eventual
hypotheses. Its former independent root has been proved, so the entire proof closure is now
checked rather than left as a conditional reduction.
:::

:::theorem "s2:prob:count-borel" (lean := "WP.Probability.pointMeasure_toMeasure_measurable, WP.Probability.pointMeasure_borel_eval_measurable, WP.External.pointMeasure_count_measurable")
The map from the actual vague point-measure space to its underlying measure is measurable.
Every Borel evaluation is measurable, including the exact original count-measurability target.
The original countable-basis reconstruction targets are proved below using this same Borel structure.
:::

:::theorem "s2:prob:pairing" (lean := "WP.Probability.compactBorelVaguePairing") (uses := "s2:prob:ae-map, s2:prob:count-borel")
A continuous compact cutoff localizes the actual vague space to finite measures. Bounded
Borel pairings are measurable and continuous at a measure assigning no mass to discontinuities.
The exact CompactBorelVaguePairing interface is supplied by a proof, with zero total mass
handled directly and positive mass handled through normalized probability measures.
:::

:::theorem "s2:prob:topology" (lean := "WP.Probability.pointMeasure_vague_metrizable_secondCountable, WP.External.pointMeasure_nnreal_vague_metrizable_secondCountable") (uses := "s2:prob:count-borel")
Compact continuous cutoffs embed the actual vague space into a countable product of finite
measures supported on fixed compact sets. This proves metrizability and second countability
for every locally compact second-countable Hausdorff Borel space, including the empty space.
:::

:::theorem "s2:prob:count-reconstruction" (lean := "WP.External.pointMeasure_nnreal_aemeasurable_of_prefix_counts, WP.External.pointMeasure_aemeasurable_of_basis_counts") (uses := "s2:prob:topology, s2:prob:count-borel")
The exact prefix-count and continuity-basis targets reconstruct AE measurability in the
original vague-Borel space. The source measure is arbitrary; completion and countable
generation coordinate the exceptional sets without imposing a probability hypothesis.
:::

:::theorem "s2:prob:dilation" (lean := "WP.External.pointMeasure_nnreal_dilation_joint_continuous") (uses := "s2:prob:pairing, s2:prob:topology")
The actual strictly-positive measure-map dilation is jointly continuous. A neighborhood of
each positive scale has one common compact support; the finite-measure integral argument
also covers zero total mass.
:::

:::theorem "s2:prob:ppp" (lean := "WP.Probability.poissonPointProcessLaw, WP.Probability.poissonPointProcessLaw_isPoisson, WP.External.poisson_point_process_exists") (uses := "s2:prob:topology, s2:prob:count-borel")
Finite Poisson samples are actual sums of Dirac masses. Independent compact-exhaustion
layers glue into an actual locally finite point measure. Every disjoint finite window
family has exactly the required product Poisson law, including zero and atomic intensities.
:::

:::theorem "s2:prob:poisson-laplace" (lean := "WP.Probability.poisson_laplace_functional_proved, WP.External.poisson_laplace_functional") (uses := "s2:prob:count-borel")
For any given genuine PPP law, simple-window identities and dominated convergence prove
the original Laplace formula for bounded nonnegative compactly supported Borel tests.
The test need not be continuous. Zero rates, atomic intensities and repeated points are allowed.
:::

:::theorem "s2:prob:continuity-basis" (lean := "WP.Probability.pointMeasure_continuityWindowBasis_exists") (uses := "s2:prob:topology, s2:prob:count-borel")
Mass-normalized compact restrictions construct a finite control measure for an arbitrary
point-measure law. A countable semiring continuity basis then has zero random frontier
mass almost surely. This does not require finite expected local mass.
:::

:::theorem "s2:prob:vague-counts" (lean := "WP.Probability.pointMeasure_vague_of_count_vectors_proved, WP.Probability.pointMeasure_vague_of_semiring_count_laws_proved, WP.Probability.pointMeasure_vague_of_semiring_mixed_factorials_proved") (uses := "s2:prob:continuity-basis, s2:prob:positive")
All three original count-to-vague criteria are proved on the actual vague-Borel space.
Finite semiring refinements handle overlapping windows; an auxiliary count topology is
connected back by a proved continuous identity and the same Borel sets. Changing source
spaces, eventual probability and AE measurability, zero rates and empty families are retained.
:::

:::theorem "s2:prob:two-color-independence" (lean := "WP.Probability.twoColorPoissonRestrictionIndependence") (uses := "s2:prob:count-reconstruction")
The actual left and right restrictions of an arbitrary genuine two-color PPP law are
independent random point measures. Finite disjoint count laws extend to the genuine Borel
random elements; no simplicity, positive-rate or non-atomicity assumption is added.
:::

:::theorem "s2:prob:laplace-convergence" (lean := "WP.Probability.probabilityMeasure_tendsto_of_pointMeasureLaplace, WP.Probability.pointMeasureLaplaceConvergence_proved") (uses := "s2:prob:topology")
Laplace tests for all nonnegative compact continuous functions determine convergence of
arbitrary actual point-measure laws on the nonnegative real line. Countable inducing
coordinates map into a compact cube; polynomial moments give convergence there and the
inducing map reflects it without a closed-image assumption. The exact original interface
keeps separate source universes and merely eventual probability and AE measurability.
No extra tightness, moment, Poisson or simplicity hypothesis is imposed.
:::



:::theorem "s2:prob:marked-first" (lean := "WP.Probability.markedPoissonFirstPointData") (uses := "s2:prob:ppp")
Every field of the original marked-Poisson first-point interface is implemented on the actual vague-Borel point measures and original PPP law. This includes the actual measurable selector, finite whole-mark time prefixes, nonempty infinite-intensity law, diffuse-time uniqueness, exact first-point law and its probability normalization. Arbitrary original admissible intensities and atomic marks are retained. Removing D from high-level consumers requires the separate exact-specialization audit.
:::

:::theorem "s2:prob:first-convergence" (lean := "WP.Probability.markedFirstPointConvergence") (uses := "s2:prob:marked-first, s2:prob:ae-map")
The original varying-source/eventual-probability and AE-measurability first-point convergence interface is proved for actual selections, original noescape and vanishing bad-selection probability. Compact closed projections and Portmanteau handle the genuine first-point relation; no PPP hypothesis or source uniqueness is added. Removing FC preserves the original geometry and scaling assumptions.
:::

:::theorem "s2:prob:poisson-integral-moments" (lean := "WP.Probability.poissonIntegralMomentsProducer") (uses := "s2:prob:ppp")
The original Poisson integral moment interface is proved for every actual locally finite
intensity and genuine Poisson point measure law. Every bounded measurable signed real test
supported in a compact prefix has all finite natural moments, its original mean formula and
its original variance formula. Zero support, zero intensity and atomic intensities are retained.
:::

:::theorem "s2:prob:cluster-moment-connection" (lean := "WP.Critical.PantsCluster.prefixCount_poisson_moments, WP.Critical.PantsCluster.clusterWindow_allMoments, WP.Critical.PantsCluster.clusterWindow_overdispersion, WP.Critical.PantsCluster.critical_cluster_overdispersion") (uses := "s2:prob:poisson-integral-moments")
The four original cluster moment and overdispersion declarations use this actual closed
producer. Exactly their former Poisson integral moment premise is removed. Their other
quantifiers, hypotheses and full conclusions are retained. The original deformation,
boundary, Jordan, region, peripheral, single curve and figure eight inputs remain explicit.
Their actual geometric common realization remains a separate obligation.
:::

{blueprint_graph}
