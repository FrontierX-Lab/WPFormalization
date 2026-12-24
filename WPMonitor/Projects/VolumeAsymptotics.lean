import WPFormalization.External.FixedGenus
import VersoBlueprint
import WPFormalization.Volumes.FixedGenusLogarithm
import WPFormalization.Volumes.FixedCuspsProved
import WPFormalization.Volumes.CriticalVolumeLowerProved
import WPFormalization.Volumes.CriticalVolumeUpperProved
import WPFormalization.Volumes.FirstCorrection.FirstCorrectionProved
import WPFormalization.Volumes.FixedGenusPuiseux
import WPFormalization.Volumes.FixedGenusNormalization
import WPFormalization.Volumes.FixedGenusUpper

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "S2-VOLUME-ASYMPTOTICS · Exact scope and remaining roots" =>

These numerical theorems retain the original PsiTheory parameter. Fixed-cusp and critical estimates remain conditional on CCH/GIKM; the full fixed-genus estimate now has a numerical proof. None constructs the geometric volume/Psi common realization.

:::theorem "s2:volumes:fixed-cusps" (lean := "WP.fixed_cusps_universal_leading_proof, WP.HigherOrder.fixed_zero_cusps_first_correction_proof")
Both original WP-MZ-FIXED fields are covered: universal fixed-cusp leading behavior and the exact zero-cusp first correction. Their complete current proof closures retain precisely the original CCH and GIKM roots, PI-BOREL and PI-CONTOUR, after the KdV root is proved. Both fields must be audited together; the numerical PsiTheory parameter is retained.
:::

:::theorem "s2:volumes:critical" (lean := "WP.shenWu_volume_upper_proof, WP.shenWu_volume_critical_lower_proof") (uses := "s2:volumes:fixed-cusps")
Both the original global upper and critical lower estimates reduce to the same two existing CCH/GIKM roots with unchanged quantifiers and normalization. The old KdV dependency is proved. Neither this reduction nor the normal numerical PsiTheory parameter constructs the geometric volume realization.
:::

:::theorem "s2:volumes:fixed-genus-partial" (lean := "WP.FixedGenus.critical_psi_pos, WP.FixedGenus.numerator_analytic, WP.FixedGenus.numerator_critical_eq, WP.FixedGenus.third_derivative_positive_puiseux, WP.FixedGenus.normalizedVolume_exponential_identity, WP.FixedGenus.fixed_genus_normalized_volume_logarithm_upper")
This historical foundation block records the actual positive critical intersection data, entire numerator, positive local Puiseux germ, exact normalization and single-sided upper estimate. All were proved before the lower bound. The full original two-sided estimate is now supplied by the separately linked construction below; this native historical label remains unchanged.
:::



:::theorem "s2:volumes:fixed-genus-full" (lean := "WP.FixedGenus.fixed_genus_normalized_volume_logarithm_proved, WP.External.fixed_genus_normalized_volume_logarithm") (uses := "s2:volumes:fixed-genus-partial, s2:dvv:kdv")
The actual coefficient lower bound and the previously proved upper bound combine into the exact original two-sided logarithmic estimate, for every original numerical PsiTheory and fixed genus. The completed KdV proof removes the last numerical deferred root. The old foundation/upper delivery is preserved as history, while the unchanged original goal receives complete proof coverage after fresh audit.
:::

{blueprint_graph}
