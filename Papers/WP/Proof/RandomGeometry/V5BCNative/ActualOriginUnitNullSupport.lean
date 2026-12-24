import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginRetainedCuspCollar
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginKleinFaceClassification
import Papers.WP.Proof.Geometry.FiniteFramedIdealCuspLocations
import Papers.WP.Proof.Geometry.ActualNativeParabolicCusp.WidthDictionary

/-! An arbitrary true null support uses the same original cusp pole after
normalizing its physical primitive generator to width one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

/-- Unit-width normalization of the genuine signed period preserves the
original ideal fixed pole. -/
theorem actual_origin_parabolic_unit_frame_same_pole (Γ : Subgroup SL(2, ℝ))
    (g : Γ) (hg : g ∈ primitiveParabolics Γ) (Q : SL(2, ℝ)) (d : ℝ) (hd : d ≠ 0)
    (hQ : inFrame Q g = unipotent d ∨ inFrame Q g = -unipotent d) :
    ∃ (f : Γ) (B : SL(2, ℝ)), f ∈ primitiveParabolics Γ ∧
      (inFrame B f = unipotent 1 ∨ inFrame B f = -unipotent 1) ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) Complex.I =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I := by
  obtain ⟨B,e,hE,hB⟩ := WP.V5.Stage1.NativeCusp.signed_unit_width_frame Q g d hd hQ
  let v := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) Complex.I
  have hvB : ‖v‖ ≤ 1 := by
    exact (kleinAction_norm_one_iff _ (by simp : ‖Complex.I‖ ≤ 1)).mpr (by simp) |>.le
  have hEq := framed_parabolic_klein_fixed_unique Q g d hd hQ v hvB
    (WP.Geometry.HyperbolicDirichlet.framed_parabolic_klein_pole_fixed B g e hB)
  rcases hE with rfl | rfl
  · exact ⟨g,B,hg,hB,hEq⟩
  have hgInv : g⁻¹ ∈ primitiveParabolics Γ := by
    refine ⟨inv_ne_one.mpr hg.1,?_ ,primitive_inverse g hg.2.2⟩
    rw [Subgroup.coe_inv,WP.Geometry.HyperbolicModel.Axial.Uniqueness.trace_inv]
    exact hg.2.1
  have hInv := signed_inFrame_zpow_in_cusp_frame B g (-1) (by norm_num) hB (-1 : ℤ)
  refine ⟨g⁻¹,B,hgInv,?_ ,hEq⟩
  simpa only [zpow_neg_one,Int.cast_neg,Int.cast_one,neg_mul,one_mul,neg_neg,
    Subgroup.coe_inv] using hInv

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Full intrinsic contact coverage in the finite disk can use actual
width-one null frames while preserving the exact original affine roof. -/
theorem actual_cofinite_origin_unit_envelope_face_cover
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area Γ univ ≠ ⊤)
    (P : SL(2, ℝ)) (p : Γ) (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (q : ℂ) (hq : ‖q‖ < 1) :
    let W := originKleinBoundaryWeight Γ P
    ∃ x y z : ℝ,
      let X (u : ℂ) := x + y * u.re + z * u.im
      let C := {u : ℂ | ‖u‖ = 1 ∧ W u = X u}
      (∀ u : ℂ, ‖u‖ = 1 → W u ≤ X u) ∧ 0 < x ∧
      X q = sInf (originKleinBoundaryMajorantValues W q) ∧ q ∈ convexHull ℝ C ∧
      ((∃ (u : ℍ) (h : ℝ), 0 < h ∧ X = originKleinSupportPlane u h ∧ C.Finite) ∨
       ∃ (f : Γ) (Q : SL(2, ℝ)),
         let v := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I
         f ∈ primitiveParabolics Γ ∧
         (inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1) ∧
         W v = 0 ∧ X = fun u => x * (1 - (v * star u).re)) := by
  intro W
  obtain ⟨x,y,z,hX,hRoof,hHull,hKind⟩ :=
    actual_cofinite_origin_envelope_face_cover Γ hf P p hp hP q hq
  let X (u : ℂ) := x + y * u.re + z * u.im
  let C := {u : ℂ | ‖u‖ = 1 ∧ W u = X u}
  let L : ℂ := ⟨y,z⟩
  have hAff (u : ℂ) : X u = x + (L * star u).re := by
    simp only [X,L,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hxBound : ‖L‖ ≤ x := klein_affine_slope_le_of_nonnegative_boundary x L
    (fun u hu => (originKleinBoundaryWeight_nonneg Γ P u).trans
      ((hX u hu).trans_eq (hAff u)))
  have hx : 0 < x := by
    apply lt_of_le_of_ne ((norm_nonneg _).trans hxBound)
    intro hn
    have hL : L = 0 := norm_eq_zero.mp (le_antisymm (hn ▸ hxBound) (norm_nonneg _))
    have hZero (u : ℂ) : X u = 0 := by rw [hAff,hL,←hn,zero_mul,Complex.zero_re,zero_add]
    let b := originKleinPole (P⁻¹ * ((1⁻¹ : Γ) : SL(2, ℝ)))
    have hWeight : 0 < W b := by
      change 0 < originKleinBoundaryWeight Γ P
        (originKleinPole (P⁻¹ * ((1⁻¹ : Γ) : SL(2, ℝ))))
      rw [originKleinBoundaryWeight_at_site Γ P p hp hP (1 : Γ)]
      exact originKleinDecoration_pos _
    exact hWeight.not_ge ((hX b (originKleinPole_norm _)).trans_eq (hZero b))
  refine ⟨x,y,z,hX,hx,hRoof,hHull,?_⟩
  rcases hKind with h | ⟨g,Q,d,hg,hd,hQ,hZero,hQeq⟩
  · exact Or.inl h
  obtain ⟨f,B,hf,hB,hEq⟩ := actual_origin_parabolic_unit_frame_same_pole Γ g hg Q d hd hQ
  exact Or.inr ⟨f,B,hf,hB,by simpa only [hEq] using hZero,by simpa only [hEq] using hQeq⟩

end WP.V5.Brownian.BC
