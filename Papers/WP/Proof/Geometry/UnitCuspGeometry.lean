import Papers.WP.Proof.Geometry.UnitParabolicPrecision
import Papers.WP.Proof.Geometry.ParabolicPowerFrame
import Mathlib.GroupTheory.Subgroup.Centralizer
import Papers.WP.Proof.Geometry.WideCuspPrecision
import Papers.WP.Proof.Geometry.CuspTrimmingProjection
import Papers.WP.Proof.Geometry.ActualCuspBoundaryStabilizer

/-! The literal open horoballs bounded by horocycles of length one project
without overlap on the actual discrete free quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Geometry.HyperbolicCusps

open Set Function MeasureTheory HyperbolicModel HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open scoped UpperHalfPlane MatrixGroups

private theorem height_le_inv_of_lower_left (M : SL(2, ℝ)) (z : ℍ)
    (hM : 1 ≤ |M 1 0|) : (M • z).im ≤ z.im⁻¹ := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ M
  change (g • z).im ≤ z.im⁻¹
  rw [UpperHalfPlane.im_smul_eq_div_normSq]
  change |M.val.det| * z.im / Complex.normSq (UpperHalfPlane.denom g z) ≤ z.im⁻¹
  rw [M.property, abs_one, one_mul]
  have hDen := Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero g z)
  apply (div_le_iff₀ hDen).mpr
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ z.im_pos).mpr
  have hnorm : Complex.normSq (UpperHalfPlane.denom g z) =
      (M 1 0 * z.re + M 1 1) ^ 2 + (M 1 0 * z.im) ^ 2 := by
    change Complex.normSq ((M 1 0 : ℂ) * (z : ℂ) + M 1 1) = _
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
  rw [hnorm, mul_pow]
  have hc := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hM 2
  rw [sq_abs, one_pow] at hc
  nlinarith only [le_mul_of_one_le_left (sq_nonneg z.im) hc, sq_nonneg (M 1 0 * z.re + M 1 1)]

private theorem height_le_one_of_lower_left (M : SL(2, ℝ)) (z : ℍ)
    (hM : 1 ≤ |M 1 0|) (hz : 1 ≤ z.im) : (M • z).im ≤ 1 :=
  (height_le_inv_of_lower_left M z hM).trans (inv_le_one_of_one_le₀ hz)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [IsCancelSMul Γ ℍ] in
private theorem in_frame_lower_left (P : SL(2, ℝ)) (γ a : Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1) :
    (inFrame P a) 1 0 = 0 ∨ 1 ≤ |(inFrame P a) 1 0| := by
  let : DiscreteTopology (conjugatedGroup Γ P) := conjugatedGroup_discrete Γ P
  exact signed_unit_shimizu (conjugatedGroup Γ P) _ _
    (inFrame_mem Γ P γ γ.property) (inFrame_mem Γ P a a.property) hForm

/-- A deck transformation fixing the ideal point of the primitive origin cusp
is an actual power of its period. -/
theorem upper_in_frame_is_power (P : SL(2, ℝ)) (γ a : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (hc : inFrame P a 1 0 = 0) : ∃ n : ℤ, a = γ ^ n := by
  have hI : Complex.I ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hw := kleinAction_maps_closedDisk (Matrix.SpecialLinearGroup.mapGL ℝ P) hI
  have hframe := (kleinAction_I_iff_lower_zero (inFrame P a)).mpr hc
  have h := congrArg (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P)) hframe
  rw [← slKleinAction_mul_closed _ _ hI] at h
  have he : P * inFrame P (a : SL(2, ℝ)) = (a : SL(2, ℝ)) * P := by unfold inFrame; group
  rw [he, slKleinAction_mul_closed _ _ hI] at h
  exact cusp_boundary_fix_is_power Γ γ hγ P 1 (by norm_num) hForm a h

/-- One half-open period of each physical length-one cusp embeds under
the original surface quotient. -/
theorem actual_unit_cusp_period_injective (P : SL(2, ℝ))
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1) :
    InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip 1 1) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp he
  change (a : SL(2, ℝ)) • (P • z) = P • w at ha
  have hFrame : inFrame P a • z = w := by
    unfold inFrame
    rw [mul_smul, mul_smul, ha, inv_smul_smul]
  rcases in_frame_lower_left Γ P γ a hForm with hc | hc
  · obtain ⟨n, hn⟩ := upper_in_frame_is_power Γ P γ a hγ hForm hc
    have hshift : (n : ℝ) +ᵥ z = w := by
      apply (isometry_smul ℍ P).injective
      rw [hn, Subgroup.coe_zpow, framed_parabolic_zpow P γ 1 hForm, mul_one] at ha
      exact ha
    have hsmall : z.re + (n : ℝ) * 1 ∈ Ico 0 |(1 : ℝ)| := by
      have h := congrArg UpperHalfPlane.re hshift
      rw [UpperHalfPlane.vadd_re] at h
      simpa only [abs_one, mul_one, add_comm, h] using hw.1
    have hn0 : n = 0 := integer_horizontal_reduce_unique 1 z.re (by norm_num) n
      (by simpa only [abs_one] using hz.1) hsmall
    simp only [hn0, Int.cast_zero, zero_vadd] at hshift
    rw [hshift]
  · have hm := height_le_one_of_lower_left (inFrame P a) z hc hz.2.le
    rw [hFrame] at hm
    exact (hw.2.not_ge hm).elim

omit [IsCancelSMul Γ ℍ] in
private theorem cross_frame_large (P Q : SL(2, ℝ)) (γ δ a : Γ)
    (hP : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (hQ : inFrame Q δ = unipotent 1 ∨ inFrame Q δ = -unipotent 1)
    (hC : (Q⁻¹ * (a : SL(2, ℝ)) * P) 1 0 ≠ 0) :
    1 ≤ |(Q⁻¹ * (a : SL(2, ℝ)) * P) 1 0| := by
  let M := Q⁻¹ * (a : SL(2, ℝ)) * P
  let b : Γ := a * γ * a⁻¹
  have hb : inFrame Q b = M * inFrame P γ * M⁻¹ := by
    simp only [b, M, inFrame, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  obtain ⟨hs, h01, h10, h11⟩ := signed_unit_entries (inFrame P γ) hP
  have he : (inFrame Q b) 1 0 = -(inFrame P γ) 0 0 * (M 1 0) ^ 2 := by
    rw [hb]
    exact (signed_unit_conjugate_entries _ _ _ rfl h01 h10 h11).2.2.1
  have hne : (inFrame Q b) 1 0 ≠ 0 := by
    rw [he]
    have hσ : (inFrame P γ) 0 0 ≠ 0 := by intro h; simp [h] at hs
    exact mul_ne_zero (neg_ne_zero.mpr hσ) (pow_ne_zero _ hC)
  have ho := (in_frame_lower_left Γ Q δ b hQ).resolve_left hne
  rw [he, abs_mul, abs_neg, hs, one_mul, abs_pow] at ho
  by_contra! h
  have h0 : 0 ≤ |M 1 0| := abs_nonneg _
  nlinarith

private theorem cross_frame_ne_lower_zero (P Q : SL(2, ℝ)) (γ δ a : Γ)
    (hγ : γ ∈ primitiveParabolics Γ) (hδ : δ ∈ primitiveParabolics Γ)
    (hP : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (hQ : inFrame Q δ = unipotent 1 ∨ inFrame Q δ = -unipotent 1)
    (hDistinct : ¬ ∃ b : Γ, δ = b * γ * b⁻¹ ∨ δ = b * γ⁻¹ * b⁻¹) :
    (Q⁻¹ * (a : SL(2, ℝ)) * P) 1 0 ≠ 0 := by
  let M := Q⁻¹ * (a : SL(2, ℝ)) * P
  let d : ℝ := 1 / 8
  let Y := |(1 : ℝ)| / (2 * Real.sinh d)
  have hd : 0 < d := by norm_num [d]
  have hY : 0 < Y := by
    exact div_pos (by norm_num) (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hd))
  intro hz
  obtain ⟨z, h₁, h₂⟩ := exists_high_point_upper M hz Y hY
  have hpγ : P • z ∈ displacementRegion γ d := by
    rw [displacementRegion_horoball P γ 1 d hd hP]
    exact ⟨z, h₁, rfl⟩
  have hpδ : Q • (M • z) ∈ displacementRegion δ d := by
    rw [displacementRegion_horoball Q δ 1 d hd hQ]
    exact ⟨M • z, h₂, rfl⟩
  have he : Q • (M • z) = (a : SL(2, ℝ)) • (P • z) := by
    dsimp only [M]
    simp only [mul_smul, smul_inv_smul]
  have hq : OrbitSurface.projection Γ (Q • (M • z)) =
      OrbitSurface.projection Γ (P • z) := by
    rw [he]
    exact OrbitSurface.projection_smul Γ a _
  exact hDistinct (primitive_conjugate_of_cuspRegion_inter Γ d (by norm_num [d]) γ δ hγ hδ _
    ⟨_, hpγ, rfl⟩ ⟨_, hpδ, hq⟩)

/-- A deck translate of the width-one horoball outside its own stabilizer
has height at most the inverse original height in the same frame. -/
theorem actual_unit_cusp_other_translate_height (P : SL(2, ℝ))
    (γ a : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (ha : a ∉ Subgroup.zpowers γ) (z : ℍ) :
    (inFrame P a • z).im ≤ z.im⁻¹ := by
  apply height_le_inv_of_lower_left
  refine (in_frame_lower_left Γ P γ a hForm).resolve_left ?_
  intro h0
  obtain ⟨k,hk⟩ := upper_in_frame_is_power Γ P γ a hγ hForm h0
  exact ha ⟨k,hk.symm⟩

/-- The same inverse-height bound holds for all lifts of every other
labelled width-one cusp, with both possible signs of their SL lifts. -/
theorem actual_unit_cusp_distinct_translate_height (P Q : SL(2, ℝ)) (γ δ a : Γ)
    (hγ : γ ∈ primitiveParabolics Γ) (hδ : δ ∈ primitiveParabolics Γ)
    (hP : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (hQ : inFrame Q δ = unipotent 1 ∨ inFrame Q δ = -unipotent 1)
    (hDistinct : ¬ ∃ b : Γ, δ = b * γ * b⁻¹ ∨ δ = b * γ⁻¹ * b⁻¹)
    (z : ℍ) :
    ((Q⁻¹ * (a : SL(2, ℝ)) * P) • z).im ≤ z.im⁻¹ :=
  height_le_inv_of_lower_left _ z (cross_frame_large Γ P Q γ δ a hP hQ
    (cross_frame_ne_lower_zero Γ P Q γ δ a hγ hδ hP hQ hDistinct))

/-- All nonstabilizing elements have displacement at least twice the log
height in the original hyperbolic plane. -/
theorem actual_unit_cusp_noncusp_displacement (P : SL(2, ℝ))
    (γ a : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (ha : a ∉ Subgroup.zpowers γ) (z : ℍ) :
    2 * Real.log z.im ≤ dist (P • z) ((a : SL(2, ℝ)) • (P • z)) := by
  let w := inFrame P a • z
  have hIm : w.im ≤ z.im⁻¹ := actual_unit_cusp_other_translate_height Γ P γ a hγ hForm ha z
  have hLog := Real.log_le_log w.im_pos hIm
  rw [Real.log_inv] at hLog
  have hDist : dist z w = dist (P • z) ((a : SL(2, ℝ)) • (P • z)) := by
    rw [← (isometry_smul ℍ P).dist_eq]
    simp only [w,inFrame,mul_smul,smul_inv_smul]
  have hMetric := UpperHalfPlane.dist_log_im_le z w
  rw [Real.dist_eq,hDist] at hMetric
  linarith only [hMetric,hLog,le_abs_self (Real.log z.im - Real.log w.im)]

/-- The centralizer of each original nonzero power of a unit cusp
generator is the same genuine primitive cyclic stabilizer. -/
theorem actual_unit_cusp_centralizer_power (P : SL(2, ℝ)) (γ : Γ)
    (hγ : γ ∈ primitiveParabolics Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (k : ℤ) (hk : k ≠ 0) :
    Subgroup.centralizer ({γ^k} : Set Γ) = Subgroup.zpowers γ := by
  ext a
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro ha
    have hComm : Commute (inFrame P ((γ : SL(2,ℝ))^k)) (inFrame P a) := by
      have h : Commute a (γ^k) := ha
      have hh := (h.symm.map Γ.subtype).map (MulAut.conj P⁻¹).toMonoidHom
      change Commute ((MulAut.conj P⁻¹) ((γ^k : Γ):SL(2,ℝ)))
        ((MulAut.conj P⁻¹) (a:SL(2,ℝ))) at hh
      simpa only [inFrame, MulAut.conj_apply, inv_inv, Subgroup.coe_zpow] using hh
    have hk' : ((k:ℝ)*1) ≠ 0 := mul_ne_zero (by exact_mod_cast hk) (by norm_num)
    obtain ⟨q,hq⟩ := signed_unipotent_of_commute_signed _ _ _ hk'
      (signed_inFrame_zpow_in_cusp_frame P γ 1 (by norm_num) hForm k) hComm
    have h0 : (inFrame P a) 1 0 = 0 := by
      rcases hq with hq | hq <;> simp [hq,unipotent]
    obtain ⟨m,hm⟩ := upper_in_frame_is_power Γ P γ a hγ hForm h0
    exact ⟨m,hm.symm⟩
  · rintro ⟨m,rfl⟩
    exact ((Commute.refl γ).zpow_zpow m k).eq

/-- The length-one trim regions of distinct boundary classes are disjoint
on the actual surface, including either sign of their SL lifts. -/
theorem actual_distinct_unit_cusp_disjoint (P Q : SL(2, ℝ)) (γ δ : Γ)
    (hγ : γ ∈ primitiveParabolics Γ) (hδ : δ ∈ primitiveParabolics Γ)
    (hP : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (hQ : inFrame Q δ = unipotent 1 ∨ inFrame Q δ = -unipotent 1)
    (hDistinct : ¬ ∃ b : Γ, δ = b * γ * b⁻¹ ∨ δ = b * γ⁻¹ * b⁻¹) :
    Disjoint
      (OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 1))
      (OrbitSurface.projection Γ '' ((fun z : ℍ => Q • z) '' horoballStrip 1 1)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, he⟩
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp he.symm
  change (a : SL(2, ℝ)) • (P • z) = Q • w at ha
  let M := Q⁻¹ * (a : SL(2, ℝ)) * P
  have hMw : M • z = w := by dsimp [M]; rw [mul_smul, mul_smul, ha, inv_smul_smul]
  have hLarge := cross_frame_large Γ P Q γ δ a hP hQ
    (cross_frame_ne_lower_zero Γ P Q γ δ a hγ hδ hP hQ hDistinct)
  exact hw.2.not_ge (hMw ▸ height_le_one_of_lower_left M z hLarge hz.2.le)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The half-open period and the full open unit horoball have the same
physical image. -/
theorem actual_unit_cusp_period_image (P : SL(2, ℝ)) (γ : Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1) :
    OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 1) =
      OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' {z : ℍ | 1 < z.im}) := by
  apply Set.Subset.antisymm
  · exact image_mono (image_mono fun _ hz => hz.2)
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨n, hn⟩ := exists_integer_horizontal_reduce 1 z.re (by norm_num)
    refine ⟨P • ((n : ℝ) +ᵥ z), ⟨_, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · simpa only [UpperHalfPlane.vadd_re, add_comm, abs_one, mul_one] using hn
    · rw [UpperHalfPlane.vadd_im]
      exact hz
    · have he := framed_parabolic_zpow P (γ : SL(2, ℝ)) 1 hForm n z
      rw [mul_one] at he
      rw [← he]
      exact OrbitSurface.projection_smul Γ (γ ^ n) (P • z)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The actual cusp bodies defined by their embedded periods are open. -/
theorem actual_unit_cusp_open (P : SL(2, ℝ)) (γ : Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1) :
    IsOpen (OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 1)) := by
  rw [actual_unit_cusp_period_image Γ P γ hForm]
  exact (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _
    ((Homeomorph.smul P : ℍ ≃ₜ ℍ).isOpenMap _ (isOpen_lt continuous_const UpperHalfPlane.continuous_im))

private theorem same_unit_boundary_avoids (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1) (x : ℝ) :
    physicalHorocyclePoint Γ P 1 (by norm_num) x ∉
      OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 1) := by
  let z : ℍ := ⟨⟨x, 1⟩, by norm_num⟩
  rintro ⟨_, ⟨w, hw, rfl⟩, hp⟩
  change OrbitSurface.projection Γ (P • w) = OrbitSurface.projection Γ (P • z) at hp
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hp.symm
  change (a : SL(2, ℝ)) • (P • z) = P • w at ha
  rcases in_frame_lower_left Γ P γ a hForm with he | he
  · obtain ⟨n, hn⟩ := upper_in_frame_is_power Γ P γ a hγ hForm he
    rw [hn, Subgroup.coe_zpow, framed_parabolic_zpow P γ 1 hForm] at ha
    have hzw := (isometry_smul ℍ P).injective ha
    have hwim := congrArg UpperHalfPlane.im hzw
    rw [UpperHalfPlane.vadd_im] at hwim
    exact hw.2.ne' hwim.symm
  · have hFrame : inFrame P a • z = w := by
      unfold inFrame
      rw [mul_smul, mul_smul, ha, inv_smul_smul]
    have hm := height_le_one_of_lower_left (inFrame P a) z he (by rfl)
    rw [hFrame] at hm
    exact hw.2.not_ge hm

private theorem distinct_unit_boundary_avoids (P Q : SL(2, ℝ)) (γ δ : Γ)
    (hγ : γ ∈ primitiveParabolics Γ) (hδ : δ ∈ primitiveParabolics Γ)
    (hP : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (hQ : inFrame Q δ = unipotent 1 ∨ inFrame Q δ = -unipotent 1)
    (hDistinct : ¬ ∃ b : Γ, δ = b * γ * b⁻¹ ∨ δ = b * γ⁻¹ * b⁻¹)
    (x : ℝ) :
    physicalHorocyclePoint Γ P 1 (by norm_num) x ∉
      OrbitSurface.projection Γ '' ((fun z : ℍ => Q • z) '' horoballStrip 1 1) := by
  let z : ℍ := ⟨⟨x, 1⟩, by norm_num⟩
  rintro ⟨_, ⟨w, hw, rfl⟩, hp⟩
  change OrbitSurface.projection Γ (Q • w) = OrbitSurface.projection Γ (P • z) at hp
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hp.symm
  change (a : SL(2, ℝ)) • (P • z) = Q • w at ha
  let M := Q⁻¹ * (a : SL(2, ℝ)) * P
  have hMw : M • z = w := by dsimp [M]; rw [mul_smul, mul_smul, ha, inv_smul_smul]
  have hLarge := cross_frame_large Γ P Q γ δ a hP hQ
    (cross_frame_ne_lower_zero Γ P Q γ δ a hγ hδ hP hQ hDistinct)
  exact hw.2.not_ge (hMw ▸ height_le_one_of_lower_left M z hLarge (by rfl))

/-- Each actual horocycle at the chosen clipping height stays in the
retained part, even where two such horocycles touch. -/
theorem actual_unit_horocycle_outside_cusp
    {ι : Type*} (P : ι → SL(2, ℝ)) (g : ι → primitiveParabolics Γ)
    (hFrame : ∀ i, inFrame (P i) (g i).val = unipotent 1 ∨
      inFrame (P i) (g i).val = -unipotent 1)
    (hDistinct : ∀ i j : ι, i ≠ j →
      ¬ ∃ b : Γ, (g j).val = b * (g i).val * b⁻¹ ∨ (g j).val = b * (g i).val⁻¹ * b⁻¹)
    (i j : ι) (x : ℝ) :
    physicalHorocyclePoint Γ (P i) 1 (by norm_num) x ∉
      OrbitSurface.projection Γ '' ((fun z : ℍ => P j • z) '' horoballStrip 1 1) := by
  by_cases h : i = j
  · subst j
    exact same_unit_boundary_avoids Γ (P i) (g i).val (g i).property (hFrame i) x
  · exact distinct_unit_boundary_avoids Γ (P i) (P j) (g i).val (g j).val
      (g i).property (g j).property (hFrame i) (hFrame j) (hDistinct i j h) x

private theorem height_le_wide_of_lower_left (M : SL(2, ℝ)) (z : ℍ) (Y : ℝ)
    (hM : 2 ≤ |M 1 0|) (hY : 1 / 2 ≤ Y) (hz : Y ≤ z.im) : (M • z).im ≤ Y := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ M
  change (g • z).im ≤ Y
  rw [UpperHalfPlane.im_smul_eq_div_normSq]
  change |M.val.det| * z.im / Complex.normSq (UpperHalfPlane.denom g z) ≤ Y
  rw [M.property, abs_one, one_mul]
  have hDen := Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero g z)
  apply (div_le_iff₀ hDen).mpr
  have hNorm : Complex.normSq (UpperHalfPlane.denom g z) =
      (M 1 0 * z.re + M 1 1) ^ 2 + (M 1 0 * z.im) ^ 2 := by
    change Complex.normSq ((M 1 0 : ℂ) * (z : ℂ) + M 1 1) = _
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
  have hY₀ : 0 ≤ Y := by linarith
  have hS := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hM 2
  rw [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at hS
  have hP : 1 ≤ Y * ((M 1 0) ^ 2 * z.im) := by
    calc
      _ = (1 / 2 : ℝ) * (4 * (1 / 2)) := by norm_num
      _ ≤ Y * ((M 1 0) ^ 2 * z.im) := by gcongr; linarith
  have hLong := mul_le_mul_of_nonneg_right hP z.im_pos.le
  have hNN := mul_nonneg hY₀ (sq_nonneg (M 1 0 * z.re + M 1 1))
  rw [hNorm, mul_pow, mul_add]
  nlinarith only [hLong, hNN]

/-- An actual cusp of circumference at most two still has an injective
complete half-open period on the original quotient surface. -/
theorem actual_wide_cusp_period_injective (P : SL(2, ℝ))
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (Y : ℝ) (hY : 1 / 2 ≤ Y) :
    InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip 1 Y) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp he
  change (a : SL(2, ℝ)) • (P • z) = P • w at ha
  have hFrame : inFrame P a • z = w := by
    unfold inFrame
    rw [mul_smul, mul_smul, ha, inv_smul_smul]
  have h := framed_unit_parabolic_lower_left_two Γ P P γ γ a hForm hForm
  change (inFrame P a) 1 0 = 0 ∨ 2 ≤ |(inFrame P a) 1 0| at h
  rcases h with hc | hc
  · obtain ⟨n, hn⟩ := upper_in_frame_is_power Γ P γ a hγ hForm hc
    have hshift : (n : ℝ) +ᵥ z = w := by
      apply (isometry_smul ℍ P).injective
      rw [hn, Subgroup.coe_zpow, framed_parabolic_zpow P γ 1 hForm, mul_one] at ha
      exact ha
    have hsmall : z.re + (n : ℝ) * 1 ∈ Ico 0 |(1 : ℝ)| := by
      have h := congrArg UpperHalfPlane.re hshift
      rw [UpperHalfPlane.vadd_re] at h
      simpa only [abs_one, mul_one, add_comm, h] using hw.1
    have hn0 : n = 0 := integer_horizontal_reduce_unique 1 z.re (by norm_num) n
      (by simpa only [abs_one] using hz.1) hsmall
    simp only [hn0, Int.cast_zero, zero_vadd] at hshift
    rw [hshift]
  · have hm := height_le_wide_of_lower_left (inFrame P a) z Y hc hY hz.2.le
    rw [hFrame] at hm
    exact (hw.2.not_ge hm).elim

/-- Disjointness at the actual width-two threshold, including any smaller
horocycle. This is the geometric input of the occupation formula (20.5). -/
theorem actual_distinct_wide_cusp_disjoint (P Q : SL(2, ℝ)) (γ δ : Γ)
    (hγ : γ ∈ primitiveParabolics Γ) (hδ : δ ∈ primitiveParabolics Γ)
    (hP : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (hQ : inFrame Q δ = unipotent 1 ∨ inFrame Q δ = -unipotent 1)
    (hDistinct : ¬ ∃ b : Γ, δ = b * γ * b⁻¹ ∨ δ = b * γ⁻¹ * b⁻¹)
    (Y : ℝ) (hY : 1 / 2 ≤ Y) :
    Disjoint
      (OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 Y))
      (OrbitSurface.projection Γ '' ((fun z : ℍ => Q • z) '' horoballStrip 1 Y)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, he⟩
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp he.symm
  change (a : SL(2, ℝ)) • (P • z) = Q • w at ha
  let M := Q⁻¹ * (a : SL(2, ℝ)) * P
  have hMw : M • z = w := by dsimp [M]; rw [mul_smul, mul_smul, ha, inv_smul_smul]
  have hLarge := (framed_unit_parabolic_lower_left_two Γ P Q γ δ a hP hQ).resolve_left
    (cross_frame_ne_lower_zero Γ P Q γ δ a hγ hδ hP hQ hDistinct)
  exact hw.2.not_ge (hMw ▸ height_le_wide_of_lower_left M z Y hLarge hY hz.2.le)

end WP.Geometry.HyperbolicCusps
