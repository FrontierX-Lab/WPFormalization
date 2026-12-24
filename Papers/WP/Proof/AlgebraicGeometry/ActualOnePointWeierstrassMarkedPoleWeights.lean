import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedPunctureIso
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassAffineInverseShapes
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassWeightStabilizer

/-! The original marked local pole profile identifies the actual weight of a marked isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

section Local

variable {R : Type} [CommRing R] [IsLocalRing R] {A B A' B' : R}

/-- A genuine marked isomorphism of short cubics acts by one unit on the original
coefficient pair and the two actual affine coordinates. -/
theorem markedCubicIso_weight_of_localPoles (e : MarkedCubicIso R A B A' B')
    (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R)) :
    let r := markedCubicIso_affineAlgEquiv R A B A' B' e
    let G := algebraMap R (zChartAlgebra A B)
    ∃ u : Rˣ, A' = (u : R) ^ 4 * A ∧ B' = (u : R) ^ 6 * B ∧
      r (zChartAlgebraX A' B') = G ((u : R) ^ 2) * zChartAlgebraX A B ∧
      r (zChartAlgebraY A' B') = G ((u : R) ^ 3) * zChartAlgebraY A B := by
  let r := markedCubicIso_affineAlgEquiv R A B A' B' e
  obtain ⟨_, _, _, _, _, hx, hy⟩ := markedCubicIso_affine_hasPoleShapes e
  obtain ⟨a', b', c', s', d', hx', hy'⟩ := markedCubicIso_affine_hasPoleShapes e.symm
  change markedCubicIso_affineAlgEquiv R A' B' A B e.symm (zChartAlgebraX A B) =
    algebraMap R (zChartAlgebra A' B') c' +
      algebraMap R (zChartAlgebra A' B') s' * zChartAlgebraX A' B' at hx'
  change markedCubicIso_affineAlgEquiv R A' B' A B e.symm (zChartAlgebraY A B) =
    algebraMap R (zChartAlgebra A' B') a' +
      algebraMap R (zChartAlgebra A' B') b' * zChartAlgebraX A' B' +
        algebraMap R (zChartAlgebra A' B') d' * zChartAlgebraY A' B' at hy'
  rw [markedCubicIso_affineAlgEquiv_symm] at hx' hy'
  obtain ⟨_, _, hs, hd⟩ := zChartAlgebra_inverse_shapes_leadingUnits r hx hy hx' hy'
  obtain ⟨u, _, hA, hB, hX, hY⟩ := zChartAlgebra_unit_weight A B A' B' r h₂ h₃ hs hd hx hy
  exact ⟨u, hA, hB, hX, hY⟩

end Local

variable (K : Type) [Field K] [CharZero K] (A B : K)

private theorem markedAuto_weight (e : MarkedCubicIso K A B A B) :
    let r := markedCubicIso_affineAlgEquiv K A B A B e
    let G := algebraMap K (zChartAlgebra A B)
    ∃ u : zChartWeightStabilizer A B,
      r (zChartAlgebraX A B) = G ((u.val : K) ^ 2) * zChartAlgebraX A B ∧
      r (zChartAlgebraY A B) = G ((u.val : K) ^ 3) * zChartAlgebraY A B := by
  have h₂ : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
  have h₃ : IsUnit (3 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
  obtain ⟨u, hA, hB, hx, hy⟩ := markedCubicIso_weight_of_localPoles e h₂ h₃
  exact ⟨⟨u, hA.symm, hB.symm⟩, hx, hy⟩

/-- The actual marked automorphism type on the punctured coefficient plane is finite. -/
theorem markedCubicIso_finite_of_localPoles (h : A ≠ 0 ∨ B ≠ 0) :
    Finite (MarkedCubicIso K A B A B) := by
  classical
  let : Finite (zChartWeightStabilizer A B) :=
    Set.finite_coe_iff.mpr (zChartWeightStabilizer_finite A B h)
  let weight (e : MarkedCubicIso K A B A B) := (markedAuto_weight K A B e).choose
  apply Finite.of_injective weight
  intro e f hef
  have he := (markedAuto_weight K A B e).choose_spec
  have hf := (markedAuto_weight K A B f).choose_spec
  apply markedCubicIso_affineAlgEquiv_injective K A B A B
  apply zChartAlgebra_equiv_ext
  · exact he.1.trans ((congrArg (fun u : zChartWeightStabilizer A B =>
      algebraMap K (zChartAlgebra A B) ((u.val : K) ^ 2) * zChartAlgebraX A B) hef).trans hf.1.symm)
  · exact he.2.trans ((congrArg (fun u : zChartWeightStabilizer A B =>
      algebraMap K (zChartAlgebra A B) ((u.val : K) ^ 3) * zChartAlgebraY A B) hef).trans hf.2.symm)

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
