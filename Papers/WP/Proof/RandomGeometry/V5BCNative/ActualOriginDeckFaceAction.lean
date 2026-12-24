import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginNearestFinite
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginKleinFaceClassification

/-! The original deck transformations transport the full physical boundary
decoration and the genuine positive contact faces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The full original site weight is projectively covariant under every
actual deck action of the same complete marked surface. -/
theorem actual_origin_boundary_weight_deck_covariant (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (g : Γ) (q : ℂ) (hq : ‖q‖ ≤ 1) :
    let G := Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ))
    let W := originKleinBoundaryWeight Γ P
    kleinActionDenom G q * W (kleinAction G q) = 2 * W q := by
  intro G W
  let A := (g : SL(2, ℝ))
  let M (a : Γ) := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
  let u (a : Γ) := originKleinPole (M a)
  have hFrame (a : Γ) : M (g * a) = M a * A⁻¹ := by
    simp only [M,A,mul_inv_rev,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc]
  have hMap (a : Γ) : u (g * a) = kleinAction G (u a) := by
    change originKleinPole (M (g * a)) = _
    rw [hFrame]
    exact originKleinPole_precompose A (M a)
  by_cases hSite : ∃ a : Γ, u a = q
  · obtain ⟨a,rfl⟩ := hSite
    rw [←hMap]
    have hA : W (u a) = originKleinDecoration (M a) :=
      originKleinBoundaryWeight_at_site Γ P p hp hP a
    have hB : W (u (g*a)) = originKleinDecoration (M (g*a)) :=
      originKleinBoundaryWeight_at_site Γ P p hp hP (g*a)
    rw [hA,hB,hFrame]
    exact originKleinDecoration_precompose A (M a)
  · have hOff (a : Γ) : u a ≠ q := fun h => hSite ⟨a,h⟩
    have hOff' (b : Γ) : u b ≠ kleinAction G q := by
      intro h
      let a := g⁻¹ * b
      have hB : u b = kleinAction G (u a) := by
        simpa only [a,mul_inv_cancel_left] using hMap a
      have hh := congrArg (kleinAction G⁻¹) (hB.symm.trans h)
      rw [kleinAction_inv_closedDisk _ (by simpa using (originKleinPole_norm (M a)).le),
        kleinAction_inv_closedDisk _ (by simpa using hq)] at hh
      exact hOff a hh
    have hZ : W q = 0 := originKleinBoundaryWeight_off_sites Γ P q hOff
    have hZ' : W (kleinAction G q) = 0 :=
      originKleinBoundaryWeight_off_sites Γ P (kleinAction G q) hOff'
    rw [hZ,hZ',mul_zero,mul_zero]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The original nearest-site set transports, in both directions, by the literal
deck transformation and the same cusp frame. -/
theorem actual_origin_nearest_poles_deck_transport (P : SL(2, ℝ)) (g : Γ) (z : ℍ) :
    let G := Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ))
    let M (a : Γ) := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
    let N (w : ℍ) := {u | ∃ a : Γ, u = originKleinPole (M a) ∧ ActualOriginNearest Γ P w a}
    kleinAction G '' N z = N (g • z) := by
  intro G M N
  let A := (g : SL(2, ℝ))
  have hFrame (a : Γ) : M (g * a) = M a * A⁻¹ := by
    simp only [M,A,mul_inv_rev,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc]
  have hAct (a : Γ) : M (g*a) • (g • z) = M a • z := by
    change M (g*a) • (A • z) = _
    rw [hFrame,mul_smul,inv_smul_smul]
  have hMap (a : Γ) : originKleinPole (M (g*a)) = kleinAction G (originKleinPole (M a)) := by
    rw [hFrame]
    exact originKleinPole_precompose A (M a)
  have hMove (a : Γ) : ActualOriginNearest Γ P (g • z) (g*a) ↔ ActualOriginNearest Γ P z a := by
    constructor
    · intro ha b
      have hb := ha (g*b)
      change 1 / (M (g*a) • (g • z)).im ≤ 1 / (M (g*b) • (g • z)).im at hb
      rwa [hAct,hAct] at hb
    · intro ha b
      have hb := ha (g⁻¹*b)
      change 1 / (M a • z).im ≤ 1 / (M (g⁻¹*b) • z).im at hb
      rw [←hAct a,←hAct (g⁻¹*b)] at hb
      simpa only [mul_inv_cancel_left] using hb
  ext u
  constructor
  · rintro ⟨w,⟨a,rfl,ha⟩,rfl⟩
    exact ⟨g*a,(hMap a).symm,(hMove a).mpr ha⟩
  · rintro ⟨b,rfl,hb⟩
    let a := g⁻¹ * b
    have he : g*a = b := mul_inv_cancel_left _ _
    refine ⟨originKleinPole (M a),⟨a,rfl,(hMove a).mp (he.symm ▸ hb)⟩,?_⟩
    rw [←hMap,he]

set_option maxHeartbeats 2300000 in
-- The normalized relative matrix is literally unchanged after reindexing by the same deck element.
/-- Moving an actual null cusp lift by a deck element leaves the full list
of its original contact abscissas identical in the transported frame. -/
theorem actual_origin_null_fan_deck_transport (P Q : SL(2, ℝ)) (p g : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (r : ℝ) (hr : 0 < r) :
    let W := originKleinBoundaryWeight Γ P
    let B := (g : SL(2, ℝ)) * Q
    let v := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I
    let w := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) Complex.I
    let s := r * originKleinDecoration Q⁻¹ / originKleinDecoration B⁻¹
    (∀ u : ℂ, ‖u‖ = 1 → W u ≤ r * (1 - (v * star u).re)) →
    0 < s ∧ (∀ u : ℂ, ‖u‖ = 1 → W u ≤ s * (1 - (w * star u).re)) ∧
      actualOriginNullContactAbscissas Γ P B s = actualOriginNullContactAbscissas Γ P Q r := by
  intro W B v w s hMaj
  let M (a : Γ) := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
  let E := actualOriginNullContactAbscissas Γ P Q r
  let F := actualOriginNullContactAbscissas Γ P B s
  have hN (a : Γ) : M (g*a) * B = M a * Q := by
    simp only [M,B,mul_inv_rev,Subgroup.coe_inv,Subgroup.coe_mul]
    group
  have hs : 0 < s := div_pos (mul_pos hr (originKleinDecoration_pos _))
    (originKleinDecoration_pos _)
  have hC : s * originKleinDecoration B⁻¹ = r * originKleinDecoration Q⁻¹ :=
    div_mul_cancel₀ _ (originKleinDecoration_pos B⁻¹).ne'
  have hShiftMaj (a : Γ) :
      W (originKleinPole (M a)) ≤ r * (1 - (v * star (originKleinPole (M a))).re) ↔
      W (originKleinPole (M (g*a))) ≤ s * (1 - (w * star (originKleinPole (M (g*a)))).re) := by
    have h₁ := (actual_origin_null_support_site_relation Γ P Q p hp hP r a).1
    have h₂ := (actual_origin_null_support_site_relation Γ P B p hp hP s (g*a)).1
    change (_ ↔ 2 ≤ (s * originKleinDecoration B⁻¹) * ((M (g*a)*B) 1 0)^2) at h₂
    rw [hC,hN] at h₂
    exact h₁.trans h₂.symm
  have hShiftEq (a : Γ) :
      W (originKleinPole (M a)) = r * (1 - (v * star (originKleinPole (M a))).re) ↔
      W (originKleinPole (M (g*a))) = s * (1 - (w * star (originKleinPole (M (g*a)))).re) := by
    have h₁ := (actual_origin_null_support_site_relation Γ P Q p hp hP r a).2
    have h₂ := (actual_origin_null_support_site_relation Γ P B p hp hP s (g*a)).2
    change (_ ↔ 2 = (s * originKleinDecoration B⁻¹) * ((M (g*a)*B) 1 0)^2) at h₂
    rw [hC,hN] at h₂
    exact h₁.trans h₂.symm
  refine ⟨hs,?_,?_⟩
  · intro u hu
    by_cases he : ∃ a : Γ, originKleinPole (M a) = u
    · obtain ⟨b,rfl⟩ := he
      let a := g⁻¹*b
      have hab : g*a = b := mul_inv_cancel_left _ _
      exact hab ▸ (hShiftMaj a).mp (hMaj _ (originKleinPole_norm _))
    · have hZ : W u = 0 := originKleinBoundaryWeight_off_sites Γ P u
        (fun a h => he ⟨a,h⟩)
      rw [hZ]
      apply mul_nonneg hs.le
      have hw : ‖w‖ = 1 :=
        (kleinAction_norm_one_iff _ (by simp : ‖Complex.I‖ ≤ 1)).mpr (by simp)
      have hNorm : ‖w * star u‖ = 1 := by
        rw [norm_mul,Complex.star_def,Complex.norm_conj,hw,hu,mul_one]
      exact sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq hNorm)
  · change F = E
    ext x
    constructor
    · rintro ⟨b,hb,hx⟩
      let a := g⁻¹*b
      have hab : g*a = b := mul_inv_cancel_left _ _
      change x = -((M b * B) 1 1 / (M b * B) 1 0) at hx
      rw [←hab,hN] at hx
      exact ⟨a,(hShiftEq a).mpr (hab.symm ▸ hb),hx⟩
    · rintro ⟨a,ha,hx⟩
      refine ⟨g*a,(hShiftEq a).mp ha,?_⟩
      change x = -((M (g*a) * B) 1 1 / (M (g*a) * B) 1 0)
      rwa [hN]

end WP.V5.Brownian.BC
