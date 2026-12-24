import VersoBlueprint
import WPFormalization.Geometry.NefIntersectionLimit
import WPFormalization.Analysis.LorentzSignature

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "S2-NEF-FOUNDATIONS · Actual forms and explicit geometric gaps" =>

The original geometric INT-NEF realization remains open. These are general theorems about actual forms and products, under explicit signature and positivity hypotheses.

:::theorem "s2:nef:signature" (lean := "WP.NefFoundations.reverse_cauchy_schwarz_of_sigPos_le_one, WP.NefFoundations.reverse_cauchy_schwarz_of_nonneg, WP.NefFoundations.lorentzQuadratic_positive_index, WP.NefFoundations.lorentz_reverse_cauchy_schwarz")
The genuine quadratic form positive index bounds orthogonal positive dimensions and gives reverse Cauchy-Schwarz, including a zero self-square. Every finite Lorentz example has positive index exactly one. These examples are not surrogate divisor classes.
:::

:::theorem "s2:nef:weighted-intersection" (lean := "WP.NefFoundations.weightedIntersectionBilin, WP.NefFoundations.mixed_power_logconcavity_of_signature, WP.NefFoundations.common_positive_scale_iff")
Actual commutative products and a linear functional define the symmetric weighted form. Under its explicit signature and mixed-positivity hypotheses the original mixed-power exponents give log-concavity; a common positive scale cancels. No geometric Hodge index or finite-cover projection formula is supplied.
:::

:::theorem "s2:nef:positive-limit" (lean := "WP.NefFoundations.mixed_power_logconcavity_of_positive_perturbations") (uses := "s2:nef:weighted-intersection")
A genuine continuous positive perturbation and one-sided limit pass the proved inequality to its limit. The signature and nonnegativity of each positive perturbation remain explicit. Nef/ample approximation on actual DM geometry is not proved.
:::

{blueprint_graph}
