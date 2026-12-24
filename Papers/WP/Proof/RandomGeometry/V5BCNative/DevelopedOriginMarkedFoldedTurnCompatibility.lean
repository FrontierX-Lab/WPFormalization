import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginMarkedTurnCompatibility

/-! Independent actual companion choices preserve the exact folded
turn in the original angular strip formulas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- The two actual marked strip rows of a folded leaf have exact angular
turn π even when each uses an independent companion lift at the other
site of the same original ordinary seam. -/
theorem actual_finite_folded_arc_turn_weight_with_companions (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (d δ ε δ' ε' : R.cusps.lift.group) (y : ℍ) (p : ℂ) (hp : ‖p‖ = 1)
    (hEnd : (finiteOriginKleinDualCenter t R (v,d) = klein y ∧ finiteOriginKleinDualCenter t R (w,d) = p) ∨
      (finiteOriginKleinDualCenter t R (v,d) = p ∧ finiteOriginKleinDualCenter t R (w,d) = klein y)) :
    let P := finiteOriginUnitFrame t R
    let G := finiteOriginKleinTileCorner t R (v,d)
    let frame (a : R.cusps.lift.group) := P⁻¹*(a:SL(2,ℝ))
    let S := frame δ
    let T := frame ε
    let C := frame ε'*S⁻¹
    let D := frame δ'*T⁻¹
    let r := finiteOriginKleinRootAbscissa S p
    let s := finiteOriginKleinRootAbscissa T p
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G j) = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G (j+1)) = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame δ')) (G j) = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (frame ε')) (G (j+1)) = Complex.I →
    (((S • y).re < r ∧ s < (T • y).re) →
      finiteOriginMarkedArcAngle C r-finiteOriginMarkedArcAngle D s = Real.pi) ∧
    (((T • y).re < s ∧ r < (S • y).re) →
      finiteOriginMarkedArcAngle D s-finiteOriginMarkedArcAngle C r = Real.pi) := by
  intro P G frame S T C D r s hS hT hS' hT'
  let B := T*S⁻¹
  have hB : B 1 0 ≠ 0 :=
    (actual_finite_ordinary_seam_marked_root_red_arc t R hN v w j k hSide d δ ε hS hT).1
  have hC : C 1 0 ≠ 0 :=
    (actual_finite_ordinary_seam_marked_root_red_arc t R hN v w j k hSide d δ ε' hS hT').1
  have hInv (A : SL(2,ℝ)) (hA : A 1 0 ≠ 0) : A⁻¹ 1 0 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact neg_ne_zero.mpr hA
  have hD : D 1 0 ≠ 0 := by
    have ha := (actual_finite_ordinary_seam_marked_root_red_arc t R hN v w j k hSide d δ' ε hS' hT).1
    have hn := hInv (T*(frame δ')⁻¹) ha
    simpa only [mul_inv_rev,inv_inv] using hn
  have hθ₀ : finiteOriginMarkedArcAngle C r = finiteOriginMarkedArcAngle B r :=
    finiteOrigin_marked_arc_angle_same_companion_site_at_abscissa t R δ ε' ε (G (j+1))
      (finiteOriginKleinTileCorner_norm t R (v,d) (j+1)) r hT' hT hC hB
  have hReverse : B⁻¹ = S*T⁻¹ := by dsimp only [B]; rw [mul_inv_rev,inv_inv]
  have hST : (S*T⁻¹) 1 0 ≠ 0 := hReverse ▸ hInv B hB
  have hθ₁ : finiteOriginMarkedArcAngle D s = finiteOriginMarkedArcAngle B⁻¹ s := by
    rw [hReverse]
    exact finiteOrigin_marked_arc_angle_same_companion_site_at_abscissa t R ε δ' δ (G j)
      (finiteOriginKleinTileCorner_norm t R (v,d) j) s hS' hS hD hST
  rw [hθ₀,hθ₁]
  exact actual_finite_folded_marked_arc_turn_weight t R hN v w j k hSide d δ ε y p hp hEnd hS hT

end WP.V5.Brownian.BC
