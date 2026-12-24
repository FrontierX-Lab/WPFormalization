import VersoBlueprint
import WPFormalization.External.Pringsheim
import WPFormalization.External.Hadamard
import WPFormalization.External.Rouche

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "S2-COMPLEX-ANALYSIS · Original analytic roots" =>

These three independent proof chains preserve the exact original general-function goals.
Application-specific growth, coefficient and root-catalog hypotheses remain with their
callers. Monitor completion is determined by the final source-bound fresh audit.

:::theorem "s2:complex:pringsheim" (lean := "WP.Analysis.zero_free_disk_of_nonnegative_inverseCoefficients_proved, WP.External.zero_free_disk_of_nonnegative_inverseCoefficients")
Nonnegative reciprocal Taylor coefficients and absence of real zeros on the full closed
segment imply absence of zeros on the full complex closed disk. Actual coefficient shifts
and the positive boundary singularity theorem prove the radius comparison; the zero-radius
case is retained, and no analyticity of the reciprocal across unknown zeros is assumed.
:::

:::theorem "s2:complex:hadamard" (lean := "WP.Analysis.hadamard_genus_zero_of_sqrt_growth_proved, WP.External.hadamard_genus_zero_of_sqrt_growth")
For an arbitrary entire function with the exact global square-root exponential growth
bound and nonzero value at zero, an injective enumeration of all simple complex zeros
gives the unconditional genus-zero product equal to f(z)/f(0). Jensen counting, reciprocal
summability, finite Blaschke products and actual analytic logarithm bounds prove this
without a supplied quotient growth estimate or a changed ordering of zeros.
:::

:::theorem "s2:complex:rouche" (lean := "WP.Analysis.rouche_prescribed_simple_zeros, WP.External.rouche_exhausts_prescribed_zeros")
The strict comparison on the entire positive-radius circle equates actual logarithmic
derivative integrals. The argument principle counts genuine divisor multiplicities.
An arbitrary finite prescribed target catalog of actual zeros is therefore exhaustive and
simple when the equally indexed reference catalog is exhaustive and simple. Empty catalogs
are allowed; target simplicity is a conclusion.
:::

{blueprint_graph}
