import Papers.WP.Proof.Geometry.CanonicalUnitCuspTrimming
import Papers.WP.Proof.Geometry.ActualFilledNormal.OldWindowCuspClasses
import Papers.WP.Proof.Geometry.ActualFilledNormal.NormalizedCuspLift

/-! The retained core of unit-cusp trimming is an exact finite-window
observable. The original ball isometry uses the same local lift to read
both parabolic displacements and vertical coordinates. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCollar

variable (Γ Δ : Subgroup SL(2,ℝ))
  [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- The exact cutoff corresponding to the original length-one horocycle. -/
def unitCuspCut : ℝ := Real.arsinh (1/2)

theorem unitCuspCut_pos : 0 < unitCuspCut := by
  have h := Real.arsinh_lt_arsinh.mpr (show (0 : ℝ) < 1/2 by norm_num)
  simpa only [unitCuspCut,Real.arsinh_zero] using h

/-- The strict parabolic displacement threshold is below the original
unit observation margin. -/
theorem unitCuspCut_lt_half : unitCuspCut < 1 / 2 := by
  apply Real.sinh_lt_sinh.mp
  rw [unitCuspCut, Real.sinh_arsinh]
  exact Real.self_lt_sinh_iff.mpr (by norm_num)

theorem actual_unit_cusp_region_eq_cut (P : SL(2,ℝ)) (a : primitiveParabolics Γ)
    (hP : inFrame P a.val = unipotent 1 ∨ inFrame P a.val = -unipotent 1) :
    OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 1) =
      cuspClassRegionAt Γ unitCuspCut (Quotient.mk (parabolicCuspSetoid Γ) a) := by
  rw [cuspClassRegionAt_mk,cuspRegion,displacementRegion_horoball P a.val 1 unitCuspCut
    unitCuspCut_pos hP,actual_unit_cusp_period_image Γ P a.val hP]
  congr 2
  ext z
  change 1 < z.im ↔ |(1:ℝ)| / (2 * Real.sinh unitCuspCut) < z.im
  norm_num [unitCuspCut,Real.sinh_arsinh]

/-- Membership in the union of actual open cusp regions is read at any
lift, using the strict cutoff. A point on the original horocycle is kept. -/
theorem old_point_in_open_cusp_iff_short_primitive (z : ℍ) (e : ℝ) :
    (∃ c : ParabolicCuspClass Γ, OrbitSurface.projection Γ z ∈ cuspClassRegionAt Γ e c) ↔
      ∃ a : primitiveParabolics Γ, dist z (a.val • z) < 2*e := by
  constructor
  · rintro ⟨c,hc⟩
    rw [cuspClassRegionAt_representative] at hc
    obtain ⟨w,hw,hEq⟩ := hc
    obtain ⟨b,hb⟩ := (OrbitSurface.projection_eq_iff Γ w z).mp hEq
    let a := (cuspClassPrimitive Γ c).val
    let ac := b * a * b⁻¹
    have hConj : ac = MulAut.conj b a := rfl
    have hPrim : ac ∈ primitiveParabolics Γ := by
      refine ⟨?_,?_,primitive_conjugate b a (cuspClassPrimitive Γ c).property.2.2⟩
      · intro h
        have he : MulAut.conj b a = MulAut.conj b 1 := by rw [← hConj,h,map_one]
        exact (cuspClassPrimitive Γ c).property.1 ((MulAut.conj b).injective he)
      · change |Matrix.trace (ac : SL(2,ℝ)).val| = 2
        have hTrace := trace_conjugate (a : SL(2,ℝ)) (b : SL(2,ℝ))
        change Matrix.trace (ac : SL(2,ℝ)).val = Matrix.trace (a : SL(2,ℝ)).val at hTrace
        rw [hTrace]
        exact (cuspClassPrimitive Γ c).property.2.1
    refine ⟨⟨ac,hPrim⟩,?_⟩
    change dist z (ac • z) < _
    change dist w (a • w) < _ at hw
    rw [← hb]
    simpa only [ac,mul_smul,inv_smul_smul,(OrbitSurface.isometry_action Γ b).dist_eq] using hw
  · rintro ⟨a,hDist⟩
    refine ⟨Quotient.mk (parabolicCuspSetoid Γ) a,?_⟩
    rw [cuspClassRegionAt_mk]
    exact ⟨z,hDist,rfl⟩

omit [DiscreteTopology Γ] [DiscreteTopology Δ] in
private theorem short_open_cusp_transport
    (E : ℍ ≃ᵢ ℍ) (o : ℍ) (s : ℝ)
    (hFwd : ∀ a : Γ, dist (a • o) o < s → ∃ b : Δ, ∀ z : ℍ, E (a • z) = b • E z)
    (hBack : ∀ b : Δ, dist (b • E o) (E o) < s → ∃ a : Γ, ∀ z : ℍ, E (a • z) = b • E z)
    (z : ℍ) (e : ℝ) (hBudget : 2*dist z o + 2*e < s)
    (hOld : ∃ a : primitiveParabolics Γ, dist z (a.val • z) < 2*e) :
    ∃ b : primitiveParabolics Δ, dist (E z) (b.val • E z) < 2*e := by
  obtain ⟨a,ha⟩ := hOld
  have hA : dist (a.val • o) o < s := by
    have h₁ := dist_triangle (a.val • o) (a.val • z) o
    have h₂ := dist_triangle (a.val • z) z o
    rw [(OrbitSurface.isometry_action Γ a.val).dist_eq,dist_comm o z] at h₁
    rw [dist_comm (a.val • z) z] at h₂
    linarith
  obtain ⟨d,hAct,hdNe,hdPrim,_⟩ := old_window_primitive_deck_transport Γ Δ
    E o s hFwd hBack a.val hA a.property.1 a.property.2.2
  have hTrace : |Matrix.trace (d : SL(2,ℝ)).val| = 2 := by
    apply le_antisymm ?_ (abs_trace_ge_two_of_mem Δ d d.property)
    apply le_of_not_gt
    intro h
    have h' := (hyperbolic_trace_eq_of_isometric_action E (a.val : SL(2,ℝ)) (d : SL(2,ℝ)) hAct).mpr h
    rw [a.property.2.1] at h'
    exact (lt_irrefl _ h')
  refine ⟨⟨d,hdNe,hTrace,hdPrim⟩,?_⟩
  change dist (E z) (d • E z) < _
  rwa [← hAct z,E.dist_eq]

/-- The exact retained unit-cusp core inside an old observed window is
preserved by that same rooted ball isometry. A margin of one half-loop
displacement suffices, including for orientation-reversing lifts. -/
theorem actual_unit_cusp_core_read_from_old_ball {o p : ℍ} {r : ℝ} (hr : 0 < r)
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r)
    (hF : F (ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le) =
      ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le)
    (z : ball o r) (hz : dist z.val o + unitCuspCut < r) :
    (∀ c : ParabolicCuspClass Γ,
        OrbitSurface.projection Γ z.val ∉ cuspClassRegionAt Γ unitCuspCut c) ↔
      ∀ c : ParabolicCuspClass Δ,
        quotientBallRead Γ Δ F z ∉ cuspClassRegionAt Δ unitCuspCut c := by
  obtain ⟨E,hE,hRead,hFwd,hBack⟩ := pointed_ball_recognizes_short_decks_with_lift Γ Δ hr F hF
  rw [← hRead z]
  classical
  simp only [← not_exists]
  apply not_congr
  rw [old_point_in_open_cusp_iff_short_primitive,old_point_in_open_cusp_iff_short_primitive]
  have hBack' (b : Δ) (hb : dist (b • E o) (E o) < 2*r) :
      ∃ a : Γ, ∀ z : ℍ, E (a • z) = b • E z :=
    hBack b (by simpa only [hE] using hb)
  have hD : 2 * dist z.val o + 2 * unitCuspCut < 2 * r := by linarith
  refine ⟨short_open_cusp_transport Γ Δ E o (2*r) hFwd hBack' z.val _ hD,?_⟩
  have h1 (b : Δ) (hb : dist (b • E o) (E o) < 2*r) :
      ∃ a : Γ, ∀ z : ℍ, E.symm (b • z) = a • E.symm z := by
    obtain ⟨a,ha⟩ := hBack' b hb
    exact ⟨a,fun z => E.injective (by rw [E.apply_symm_apply,ha,E.apply_symm_apply])⟩
  have h2 (a : Γ) (ha : dist (a • E.symm (E o)) (E.symm (E o)) < 2*r) :
      ∃ b : Δ, ∀ z : ℍ, E.symm (b • z) = a • E.symm z := by
    simp only [E.symm_apply_apply] at ha
    obtain ⟨b,hb⟩ := hFwd a ha
    exact ⟨b,fun z => E.injective (by rw [E.apply_symm_apply,hb,E.apply_symm_apply])⟩
  have hD' : 2 * dist (E z.val) (E o) + 2 * unitCuspCut < 2 * r := by rwa [E.dist_eq]
  simpa only [E.symm_apply_apply] using
    short_open_cusp_transport Δ Γ E.symm (E o) (2*r) h1 h2 (E z.val) _ hD'

/-- In the matched primitive coordinates the vertical foot is preserved,
including under reflection of the horizontal coordinate. -/
theorem normal_cusp_lift_preserves_unit_foot (E : ℍ ≃ᵢ ℍ) (σ τ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hDeck : ∀ z : ℍ, E (σ +ᵥ z) = τ +ᵥ E z) (z : ℍ) :
    let foot (w : ℍ) : ℍ := ⟨⟨w.re,1⟩,by norm_num⟩
    E (foot z) = foot (E z) := by
  intro foot
  have h := normal_cusp_lift_coordinates E σ τ hσ hτ hDeck
  apply UpperHalfPlane.ext_re_im
  · change (E (foot z)).re = (E z).re
    rw [(h _).2,(h z).2]
    rfl
  · exact (h (foot z)).1

end WP.V5.Spectral.ActualFilledNormal
