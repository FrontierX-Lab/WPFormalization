import VersoBlueprint
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Stirling
import WPFormalization.Analysis.GammaStirling
import WPFormalization.External.SpecialFunctions
import WPFormalization.External.AsymptoticFirstOrder
import WPFormalization.External.GammaLaplace

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "S2-GAMMA-LOW · Quantitative real Gamma" =>

Global scope: SF-GAMMA-STIRLING, SF-GAMMA-RATIO and SF-BINET.
Begin with a quantitative real-variable relative remainder. Full Binet remainders remain separate.

:::lemma_ "s2:gamma:basis" (lean := "Real.convexOn_log_Gamma, Stirling.log_stirlingSeq_sdiff_le, Stirling.factorial_isEquivalent_stirling")
Existing Mathlib gives log-convexity, an integer quantitative difference bound and the factorial
asymptotic constant. An asymptotic equivalence alone does not supply a quantitative error rate.
:::

:::theorem "s2:gamma:integer-remainder" (lean := "WP.Analysis.abs_log_gamma_nat_stirling_error_le") (uses := "s2:gamma:basis")
The integer logarithmic remainder is bounded by 1/(12n). The proof sums the adjacent
Stirling bounds and uses the verified asymptotic constant to identify the tail limit.
:::

:::theorem "s2:gamma:real-remainder" (lean := "WP.Analysis.logGamma_stirling_error, WP.Analysis.gamma_stirling_relative_error, WP.External.gamma_stirling_error") (uses := "s2:gamma:basis, s2:gamma:integer-remainder")
Convex interpolation yields a real logarithmic error at most 8/x for x at least 2.
Exponentiation yields the original relative error at most 16/x for x at least 8.
The original external theorem now uses this proof with its unchanged target type.
:::

:::theorem "s2:gamma:ratio" (lean := "WP.Analysis.gamma_ratio_relative_error, WP.External.gamma_ratio_error") (uses := "s2:gamma:real-remainder")
For arbitrary fixed real shifts alpha and beta, the normalized Gamma ratio has a C/x
relative error. Explicit thresholds guarantee positive Gamma arguments and control the
fixed-shift logarithmic main term before exponentiation. The original theorem is proved.
:::

:::theorem "s2:gamma:first-correction" (lean := "WP.External.gamma_ratio_first_correction_error") (uses := "s2:gamma:ratio")
The exact Gamma recurrence and a second-order logarithmic Taylor estimate give a cubic
one-step remainder. Discrete telescoping, with the already proved zero limit, gives
the quadratic tail bound. Exponentiation preserves the exact first coefficient
(a-b)(a+b-1)/2 for arbitrary fixed real shifts a and b.
:::

:::theorem "s2:gamma:laplace" (lean := "WP.External.log_gamma_ratio_laplace") (uses := "s2:gamma:ratio")
For every positive h and a, the original shifted log-Gamma kernel is integrable after
exponential damping, and its integral equals the exact normalized log-Gamma ratio.
Frullani integration identifies the unit-step difference; independently proved zero limits
identify the constant. No arbitrary-order asymptotic remainder is used in this proof.
:::

:::theorem "s2:gamma:extensions" (lean := "WP.External.log_gamma_stirling_remainder") (uses := "s2:gamma:laplace")
The original all-order Bernoulli remainder holds for every K at least one and every x positive,
with the exact first omitted coefficient. The cotangent partial fractions, even zeta values,
finite geometric remainder and exact Laplace moments establish the sharp bound. Together
with the exact Laplace identity this completes both statements of the original SF-BINET group.
:::

{blueprint_graph}
