import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassRescaleFaithfulness
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedPoleWeights
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCoefficientStabilizers

/-! The residual order in the curvature computation is the actual marked automorphism order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

private def automorphismOfFixedUnit (A B : ℂ) (u : zChartWeightStabilizer A B) :
    MarkedCubicIso ℂ A B A B :=
  projectiveRescaleMarkedCubicIso u.val u.property.1 u.property.2

/-- The original marked automorphisms are exactly the units fixing both original coefficients. -/
def complexMarkedCubicAutomorphisms (A B : ℂ) :
    zChartWeightStabilizer A B ≃ MarkedCubicIso ℂ A B A B :=
  Equiv.ofBijective (automorphismOfFixedUnit A B) ⟨by
    intro u v eq
    let e := automorphismOfFixedUnit A B u
    obtain ⟨w, hA, hB, hx, hy⟩ := markedCubicIso_weight_of_localPoles e
      (isUnit_iff_ne_zero.mpr (by norm_num)) (isUnit_iff_ne_zero.mpr (by norm_num))
    obtain ⟨_, _, unique⟩ :=
      existsUnique_projectiveRescaleMarkedCubicIso_of_affine_readout e w hA hB hx hy
    have hu : RealisesMarkedCubicIso e u.val := ⟨u.property.1, u.property.2, rfl⟩
    have hv : RealisesMarkedCubicIso e v.val := ⟨v.property.1, v.property.2, eq.symm⟩
    exact Subtype.ext ((unique _ hu).trans (unique _ hv).symm), by
    intro e
    obtain ⟨w, hA, hB, hx, hy⟩ := markedCubicIso_weight_of_localPoles e
      (isUnit_iff_ne_zero.mpr (by norm_num)) (isUnit_iff_ne_zero.mpr (by norm_num))
    obtain ⟨u, ⟨huA, huB, he⟩, _⟩ :=
      existsUnique_projectiveRescaleMarkedCubicIso_of_affine_readout e w hA hB hx hy
    exact ⟨⟨u, huA, huB⟩, he⟩⟩

/-- Away from the two coordinate axes the original marked automorphism order is two. -/
theorem complexMarkedCubicAutomorphisms_card {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) :
    Nat.card (MarkedCubicIso ℂ A B A B) = 2 :=
  (Nat.card_congr (complexMarkedCubicAutomorphisms A B).symm).trans
    (markedShortCoefficient_rescaling_fixed_card hA hB)

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
