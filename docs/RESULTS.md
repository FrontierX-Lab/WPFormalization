# Results by paper number

Start with [Theorem 1.1](../Papers/WP/MainResult.lean#L12) for the uniform absolute expansion on the realized Weil–Petersson geometry. The [linear cutoff](../Papers/WP/MainResult.lean#L18) gives the final assertion for each sufficiently small fixed *t*.

This index covers the 26 theorems and 11 corollaries marked `paper_new` with a `v5:thm:` or `v5:cor:` ID and a numbered `theorem.` bookmark. Page numbers follow the [target register](../audit/targets.json). Each row links to selected declarations, with additional links for separate conclusions or supporting results. The [application index](../audit/application-locations.json) lists the full application names and locations.

## Volume asymptotics and coefficient estimates

| Result | Page | Topic | Lean declarations |
|---|---:|---|---|
| Thm. 1.1 | 8 | Uniform absolute expansion | [WP.actual_theorem_one_one](../Papers/WP/MainResult.lean#L12) · [Cutoff ⌊tg⌋](../Papers/WP/MainResult.lean#L18) |
| Cor. 1.2 | 8 | Zograf's constant | [`actual_corollary_one_two`](../Papers/WP/Proof/AlgebraicGeometry/ActualStableRealJointZograf.lean#L13) |
| Thm. 1.3 | 9 | Uniform volume ratios | [`actual_theorem_one_three`](../Papers/WP/Proof/AlgebraicGeometry/ActualStableRealJointRatios.lean#L17) |
| Thm. 1.4 | 10 | Ratios of adjacent degrees | [Adjacent ratios](../Papers/WP/Proof/AlgebraicGeometry/ActualStableRealJointAdjacent.lean#L28) · [One-boundary volume](../Papers/WP/Proof/AlgebraicGeometry/ActualStableRealJointRatios.lean#L70) · [Endpoint limits](../Papers/WP/Proof/AlgebraicGeometry/ActualStableRealJointAdjacent.lean#L41) · [Saddle point](../Papers/WP/Proof/Statements/Parameter.lean#L143) |
| Thm. 8.1 | 43 | Uniform marked first correction | [First correction](../Papers/WP/Proof/AlgebraicGeometry/ActualStableRealJointCoefficientControls.lean#L305) · [Coefficient identity](../Papers/WP/Proof/HigherOrder/SecondCoefficientCoherence.lean#L76) |
| Thm. 8.2 | 43 | Complete uniform marked expansion | [`actual_full_marked_expansion`](../Papers/WP/Proof/AlgebraicGeometry/ActualStableRealJointExpansionLaws.lean#L263) |
| Thm. 10.1 | 51 | Uniform Poisson-corrected extraction | [`actual_sharp_extraction`](../Papers/WP/Proof/AlgebraicGeometry/ActualStableRealJointExpansionLaws.lean#L186) |
| Thm. 10.2 | 52 | Uniform expansion at a prescribed cusp count | [`actual_canonical_expansion`](../Papers/WP/Proof/AlgebraicGeometry/ActualStableRealJointExpansionLaws.lean#L162) |
| Thm. 11.1 | 53 | Leading term of the absolute volume expansion | [`actual_absolute_volume`](../Papers/WP/Proof/AlgebraicGeometry/ActualStableRealJointSharpLeadingTerm.lean#L31) |
| Thm. 12.1 | 56 | Logarithmic rate for the full chain | [`actual_full_diagonal_chain`](../Papers/WP/Proof/AlgebraicGeometry/ActualStableRealJointDiagonal.lean#L17) |

## Short curves and the critical spectrum

| Result | Page | Topic | Lean declarations |
|---|---:|---|---|
| Cor. 14.1 | 68 | Vanishing spectral gap | [Spectral gap](../Papers/WP/Proof/Spectral/Cusps/ActualJointSmallEigenvalues.lean#L48) · [Short pairs of pants](../Papers/WP/Proof/Spectral/Cusps/ActualJointSmallEigenvalues.lean#L56) |
| Thm. 14.2 | 69 | Short-curve processes and the systole | [`joint_pants_poisson`](../Papers/WP/Proof/RandomGeometry/ActualJointSystoleLaw.lean#L39) |
| Cor. 14.4 | 72 | Small eigenvalues at shrinking and fixed thresholds | [Shrinking threshold](../Papers/WP/Proof/Spectral/Cusps/ActualJointSmallEigenvalues.lean#L64) · [Fixed threshold](../Papers/WP/Proof/Spectral/Cusps/ActualJointSmallEigenvalues.lean#L74) · [All genera](../Papers/WP/Proof/Spectral/Cusps/ActualJointSmallEigenvalues.lean#L83) |
| Thm. 14.7 | 74 | Many small residual eigenvalues | [All genera](../Papers/WP/Proof/Spectral/Cusps/ActualJointSmallEigenvalues.lean#L102) · [Growing genus](../Papers/WP/Proof/Spectral/Cusps/ActualJointSmallEigenvalues.lean#L92) |
| Thm. 14.8 | 75 | Tight lengths at arbitrary cusp density | [`tight_length_spectrum`](../Papers/WP/Proof/Tight/JointTightResult.lean#L67) |
| Cor. 14.9 | 76 | Arbitrary subcritical cusp weights | [`tight_boltzmann`](../Papers/WP/Proof/Tight/JointTightResult.lean#L78) |
| Thm. 14.10 | 76 | Critical primitive length spectrum | [Primitive spectrum](../Papers/WP/Proof/Spectral/Funnel/SchulzeExact/OriginalWPClusterLimit.lean#L841) · [Laplace functional](../Papers/WP/Proof/Spectral/Funnel/SchulzeExact/OriginalWPClusterLimit.lean#L151) |
| Thm. 15.1 | 78 | Critical exceptional spectrum | [`joint_literal_critical_orthogonal_spectrum`](../Papers/WP/Proof/Spectral/ActualJointCriticalSpectrum.lean#L59) |
| Cor. 15.9 | 86 | Gap phase diagram | [`joint_original_actual_gap_phase_diagram`](../Papers/WP/Proof/Spectral/ActualJointModelCounts.lean#L328) |

## Moving edges and growing cusp density

| Result | Page | Topic | Lean declarations |
|---|---:|---|---|
| Thm. 16.1 | 87 | The moving spectral edge | [Moving edge](../Papers/WP/Proof/Spectral/WeilPetersson/ActualTheorem16.lean#L43) · [Pants model](../Papers/WP/Proof/Spectral/WeilPetersson/ActualTheorem16Pants.lean#L45) |
| Cor. 16.2 | 88 | Spectral type at the moving edge | [Spectral type](../Papers/WP/Proof/Spectral/WeilPetersson/ActualCorollary16.lean#L48) · [Initial ranks](../Papers/WP/Proof/Spectral/WeilPetersson/ActualCorollary16.lean#L84) · [Cuspidal mean](../Papers/WP/Proof/Spectral/WeilPetersson/ActualCorollary16.lean#L111) |
| Cor. 16.3 | 88 | Rare gaps and moments | [Rare gaps](../Papers/WP/Proof/Spectral/WeilPetersson/ActualCorollary16Moments.lean#L47) · [Moments](../Papers/WP/Proof/Spectral/WeilPetersson/ActualCorollary16Moments.lean#L83) · [First energy](../Papers/WP/Proof/Spectral/WeilPetersson/ActualCorollary16Moments.lean#L73) |
| Thm. 17.1 | 89 | Supercritical spectral process | [`actual_theorem_17_1`](../Papers/WP/Proof/Spectral/Supercritical/ActualRates/ActualTheorem17.lean#L47) |
| Thm. 18.1 | 91 | Dense spectral collapse | [Rank collapse](../Papers/WP/Proof/Local/DenseActual.lean#L101) · [Failure of tightness](../Papers/WP/Proof/Local/DenseActual.lean#L114) |
| Thm. 18.3 | 93 | Poisson spectrum at growing density | [Poisson limit](../Papers/WP/Proof/Spectral/Dense/CuspPenalty/ActualDensePersistence.lean#L46) · [Rank laws](../Papers/WP/Proof/Spectral/Dense/CuspPenalty/ActualDensePositiveRanks.lean#L47) · [First cap](../Papers/WP/Proof/Spectral/Dense/CuspPenalty/ActualDenseFirstCap.lean#L47) |
| Cor. 18.4 | 93 | Residual microscopic spectrum | [Residual spectrum](../Papers/WP/Proof/Spectral/Dense/CuspPenalty/ActualCorollary.lean#L36) · [Cuspidal exclusion](../Papers/WP/Proof/Spectral/Dense/CuspPenalty/ActualJointDenseResidual.lean#L45) |

## Fixed energy, regularization and determinants

| Result | Page | Topic | Lean declarations |
|---|---:|---|---|
| Thm. 19.1 | 95 | Fixed-energy spectral density | [`joint_canonical_fixed_energy_compact_L1`](../Papers/WP/Proof/Spectral/ActualJointFixedEnergy.lean#L55) |
| Thm. 19.2 | 95 | Low spectrum at positive density | [Family and low tail](../Papers/WP/Proof/Spectral/Huang/AmbientPositiveLowTail/ActualJoint.lean#L44) · [L¹ limit](../Papers/WP/Proof/Spectral/Huang/PositiveDensityBudgets/PositiveApplication.lean#L52) · [Characterization](../Papers/WP/Proof/Spectral/Huang/PositiveDensityBudgets/PositiveApplication.lean#L67) · [Uniqueness](../Papers/WP/Proof/Spectral/Huang/PositiveDensityBudgets/PositiveApplication.lean#L81) |
| Thm. 19.3 | 96 | Universal cusp-dominated low spectrum | [Limit and low tail](../Papers/WP/Proof/Spectral/Huang/JointCompletion/Canonical.lean#L42) · [Approximations](../Papers/WP/Proof/Spectral/Huang/PositiveDensityBudgets/CuspCommonLimit.lean#L113) |
| Thm. 19.4 | 97 | Full regularized spectral law | [`joint_canonical_full_regularized_spectral_law`](../Papers/WP/Proof/Spectral/ActualJointSpectralLaw.lean#L284) |
| Cor. 19.5 | 99 | Log determinants at positive cusp density | [Determinant limit](../Papers/WP/Proof/Spectral/ActualJointSelbergLimits.lean#L64) · [Geometric identity](../Papers/WP/Proof/Spectral/ActualJointSelbergLimits.lean#L101) · [Selberg continuation](../Papers/WP/Proof/Spectral/ActualJointSelbergLimits.lean#L136) |

## Local limits and the Brownian plane

| Result | Page | Topic | Lean declarations |
|---|---:|---|---|
| Thm. 20.1 | 100 | Local WP family, quenched law and endpoints | [`joint_area_rooted_endpoints`](../Papers/WP/Proof/Local/ActualAreaEndpoints.lean#L52) |
| Thm. 20.2 | 101 | Conformal transition and Brownian dichotomy | [`joint_wp_conformal_phase`](../Papers/WP/Proof/Local/JointConformalPhase.lean#L133) |
| Cor. 20.3 | 101 | Geodesic flow at finite and infinite cusp density | [Geodesic flow](../Papers/WP/Proof/Local/JointGeodesicFlow.lean#L48) · [Hopf–Tsuji–Sullivan criterion](../Papers/WP/Proof/Local/FlowDichotomy.lean#L18) |
| Thm. 21.1 | 103 | Brownian-plane limit | [Brownian plane](../Papers/WP/Proof/Local/JointBrownianPlane.lean#L44) · [Window tests](../Papers/WP/Proof/Local/JointBrownianPlane.lean#L40) |
| Cor. 21.2 | 103 | Radial volume profile | [Volume profile](../Papers/WP/Proof/Local/JointBrownianPlane.lean#L48) · [Radial absolute continuity](../Papers/WP/Proof/Local/JointBrownianPlane.lean#L16) |

## Appendix F

| Result | Page | Topic | Lean declarations |
|---|---:|---|---|
| Thm. F.1 | 155 | Quantitative adjacent ratios | [Both error bounds](../Papers/WP/Proof/AlgebraicGeometry/ActualStableRealJointAdjacent.lean#L28) · [One-boundary volume](../Papers/WP/Proof/AlgebraicGeometry/ActualStableRealJointRatios.lean#L70) |

Theorem 1.4 and Theorem F.1 share the quantitative estimate. It gives an error of order *g*<sup>−1/8</sup> throughout the degree range and *g*<sup>−1/4</sup> for *k* ≥ ε*g* with fixed 0 < ε < 3. The one-boundary volume identity fixes the coefficient normalization.
