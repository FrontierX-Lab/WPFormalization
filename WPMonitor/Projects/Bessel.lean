import VersoBlueprint
import WPFormalization.Analysis.BesselSimple
import WPFormalization.Analysis.BesselRealZeros
import WPFormalization.Analysis.BesselDictionary

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "S2-BESSEL · Zeros of the original entire series" =>

The exact BESSEL-J0 group uses the original factorial series throughout.

:::theorem "s2:bessel:ode" (lean := "WP.Analysis.X_complex_ode, WP.Analysis.X_complex_ode_iterated, WP.Analysis.besselJ0_eq_X_deriv_square")
The actual entire series satisfies its differential equation and all differentiated jet
identities. The original J0 is exactly X-prime evaluated at the square parameter z squared over four.
:::

:::theorem "s2:bessel:simple" (lean := "WP.Analysis.derivX_zero_simple, WP.Analysis.besselJ0_zero_simple_proved") (uses := "s2:bessel:ode")
A double zero would annihilate every jet by the ODE, contradicting the entire Taylor
expansion and X-prime at zero equal to one. Every nonzero J0 zero is simple.
:::

:::theorem "s2:bessel:energy" (lean := "WP.Analysis.bessel_sturm_energy_identity, WP.Analysis.bessel_sturm_parameter_real_nonneg")
The complex Sturm identity on the real unit interval equates the spectral parameter times
a strictly positive mass integral with a nonnegative energy. Boundary terms vanish exactly.
:::

:::theorem "s2:bessel:real" (lean := "WP.Analysis.besselJ0_zeros_real_proved") (uses := "s2:bessel:ode, s2:bessel:energy")
Applying the identity to the actual entire series forces every complex J0 zero to be real.
:::

:::theorem "s2:bessel:original" (lean := "WP.External.besselJ0_zeros_real, WP.External.besselJ0_positive_zero, WP.External.besselJ0_zero_simple") (uses := "s2:bessel:simple, s2:bessel:real")
All three original group targets now have proofs. The existing positive zero uses the
original alternating-series estimates and intermediate value theorem.
:::

{blueprint_graph}
