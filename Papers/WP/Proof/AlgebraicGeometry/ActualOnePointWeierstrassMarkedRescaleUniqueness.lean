import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassGlobalMarkedWeights
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassRescaleFaithfulness

/-! Uniqueness of the original marked projective rescaling over an affine coefficient base. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R : Type} [CommRing R] {A B A' B' : R}

/-- Every marked cubic isomorphism over a base with two and three invertible
is the actual projective rescaling by a unique unit of that base. -/
theorem existsUnique_projectiveRescaleMarkedCubicIso_overRing
    (e : MarkedCubicIso R A B A' B') (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R)) :
    ∃! u : Rˣ, RealisesMarkedCubicIso e u := by
  obtain ⟨u, hA, hB, hX, hY⟩ := markedCubicIso_weight_overRing e h₂ h₃
  exact existsUnique_projectiveRescaleMarkedCubicIso_of_affine_readout e u hA hB hX hY

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
