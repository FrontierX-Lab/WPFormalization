import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginDeckFaceAction
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginNullSidePair
import Papers.WP.Proof.Spectral.Cusps.ActualCuspAtlasCompleteness

/-! The actual null faces have one deck orbit per retained labelled cusp.
Their genuine finite fan data is carried in the transported original frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier
open WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Brownian.BC

/-- An actual null supporting cusp is a lift of one distinct retained
label. Its original normalized affine plane is the transported one of
that retained label, with the entire contact list preserved in its frame. -/
theorem actual_origin_null_face_from_retained_label {Δ : SurfaceGroup} {n : ℕ}
    (S : LabelledCuspGeometry Δ n) (i : Fin n)
    (f : S.lift.group) (Q : SL(2, ℝ)) (r : ℝ)
    (hf : f ∈ primitiveParabolics S.lift.group)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1) :
    let Γ := S.lift.group
    let P := S.atlas.scaling (S.labels i)
    let W := originKleinBoundaryWeight Γ P
    let v := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I
    (∀ u : ℂ, ‖u‖ = 1 → W u ≤ r * (1 - (v * star u).re)) →
    (actualOriginNullContactAbscissas Γ P Q r).Nonempty →
    ∃ (j : Fin n) (g : Γ) (s : ℝ),
      let A := S.atlas.scaling (S.labels j)
      let B := (g : SL(2, ℝ)) * A
      let w := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) Complex.I
      j ≠ i ∧ 0 < s ∧
      (∀ u : ℂ, ‖u‖ = 1 → W u ≤ s * (1 - (w * star u).re)) ∧
      (actualOriginNullContactAbscissas Γ P A s).Nonempty ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) Complex.I = v ∧
      r = s * originKleinDecoration A⁻¹ / originKleinDecoration B⁻¹ ∧
      actualOriginNullContactAbscissas Γ P B r = actualOriginNullContactAbscissas Γ P A s := by
  intro Γ P W v hMaj hNe
  let _ : DiscreteTopology Γ := S.discrete
  let _ : IsCancelSMul Γ ℍ := S.free
  let C := S.atlas
  let p := C.generator (S.labels i)
  have hp := atlas_generator_primitive Γ C (S.labels i)
  have hP := atlas_generator_signed_frame Γ C (S.labels i)
  let fClass : ParabolicCuspClass Γ := Quotient.mk (parabolicCuspSetoid Γ) ⟨f,hf⟩
  obtain ⟨k,hk⟩ := CuspAtlasCount.cuspClass_surjective Γ C fClass
  let j := S.labels.symm k
  have hj : S.labels j = k := S.labels.apply_symm_apply k
  let A := C.scaling (S.labels j)
  let gA := C.generator (S.labels j)
  have hA := atlas_generator_signed_frame Γ C (S.labels j)
  have hgA := atlas_generator_primitive Γ C (S.labels j)
  have hClass : (Quotient.mk (parabolicCuspSetoid Γ) ⟨gA,hgA⟩ : ParabolicCuspClass Γ) = fClass := by
    change CuspAtlasCount.cuspClass Γ C (S.labels j) = fClass
    rwa [hj]
  obtain ⟨g,hg⟩ := (primitive_cuspClass_eq_iff_pole_orbit Γ gA f hgA hf A Q 1 1
    one_ne_zero one_ne_zero hA hQ).mp hClass
  let B := (g : SL(2, ℝ)) * A
  let w := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) Complex.I
  have hPol : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) Complex.I = v := by
    rw [show B = (g : SL(2, ℝ)) * A from rfl,slKleinAction_mul_closed _ _ (by simp)]
    exact hg
  have hv : ‖v‖ = 1 := (kleinAction_norm_one_iff _ (by simp : ‖Complex.I‖ ≤ 1)).mpr (by simp)
  have hvSelf : (v * star v).re = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,hv,one_pow]
  have hV : W v = 0 := by
    have h := hMaj v hv
    rw [hvSelf,sub_self,mul_zero] at h
    exact h.antisymm (originKleinBoundaryWeight_nonneg Γ P v)
  have hji : j ≠ i := by
    intro he
    have hAP : A = P := by dsimp only [A,P,C]; rw [he]
    have hPole := originKleinPole_eq_actual_ideal_point B⁻¹
    rw [inv_inv,hPol,show B⁻¹ = P⁻¹ * ((g⁻¹ : Γ) : SL(2, ℝ)) by
      simp only [B,hAP,mul_inv_rev,Subgroup.coe_inv]] at hPole
    have hWt : 0 < W v := by
      rw [←hPole]
      change 0 < originKleinBoundaryWeight Γ P
        (originKleinPole (P⁻¹ * ((g⁻¹ : Γ) : SL(2, ℝ))))
      rw [originKleinBoundaryWeight_at_site Γ P p hp hP g]
      exact originKleinDecoration_pos _
    exact hWt.ne' hV
  have hD := actual_labelled_retained_relative_entry_ne_zero S i j hji.symm
  obtain ⟨s,hs,hS,hSNe⟩ :=
    actual_retained_cusp_origin_null_support_exists Γ P A p gA hp hP hA hD
  let t := s * originKleinDecoration A⁻¹ / originKleinDecoration B⁻¹
  obtain ⟨ht,hBM,hEq⟩ := actual_origin_null_fan_deck_transport Γ P A p g hp hP s hs hS
  have hBNe : (actualOriginNullContactAbscissas Γ P B t).Nonempty := by
    rwa [show actualOriginNullContactAbscissas Γ P B t =
      actualOriginNullContactAbscissas Γ P A s from hEq]
  obtain ⟨x,hx⟩ := hBNe
  let u := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (finiteKleinIdeal x)
  have hU := actual_origin_null_fan_site_contact Γ P B p hp hP t x hx
  have hUx : W u = t * (1 - (v * star u).re) := by
    have h := hU.2.1
    rwa [hPol] at h
  obtain ⟨y,hy,_⟩ := actual_origin_null_positive_contact_coordinate Γ P Q p hp hP t u hU.2.2 hUx
  have hTM (a : ℂ) (ha : ‖a‖ = 1) : W a ≤ t * (1 - (v * star a).re) := by
    have h := hBM a ha
    rwa [hPol] at h
  have hrt : r = t :=
    actual_origin_null_support_coefficient_unique Γ P Q p hp hP r t hMaj hTM hNe ⟨y,hy⟩
  exact ⟨j,g,s,hji,hs,hS,hSNe,hPol,hrt,hrt.symm ▸ hEq⟩

end WP.V5.Brownian.BC
