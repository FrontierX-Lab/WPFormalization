import Papers.WP.Proof.Geometry.CanonicalUnitCuspTrimming
import Papers.WP.Proof.Geometry.UnitCuspGeometry

/-! The actual orbit distance displaced by unit-cusp trimming, including
its exact conditional area tail used in (21.3). -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Geometry.HyperbolicCusps

open Set Function Metric MeasureTheory HyperbolicModel HyperbolicModel.Axial
open HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicMargulis
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [IsCancelSMul Γ ℍ] in
private theorem log_height_le_dist_outside_unit_cusp (P : SL(2,ℝ)) (γ : Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (z w : ℍ)
    (hOutside : OrbitSurface.projection Γ w ∉
      OrbitSurface.projection Γ '' ((fun v : ℍ => P • v) '' horoballStrip 1 1)) :
    Real.log z.im ≤ dist (OrbitSurface.projection Γ (P • z)) (OrbitSurface.projection Γ w) := by
  obtain ⟨a,ha⟩ := OrbitSurface.exists_dist_projection_eq Γ (P • z) w
  let q := P⁻¹ • ((a : SL(2,ℝ)) • w)
  have hq : q.im ≤ 1 := by
    by_contra! hq
    apply hOutside
    rw [actual_unit_cusp_period_image Γ P γ hForm]
    refine ⟨P • q,⟨q,hq,rfl⟩,?_⟩
    dsimp only [q]
    rw [smul_inv_smul]
    exact OrbitSurface.projection_smul Γ a w
  have he : dist z q = dist (P • z) ((a : SL(2,ℝ)) • w) := by
    simpa only [q,inv_smul_smul] using (isometry_smul ℍ P⁻¹).dist_eq (P • z) ((a : SL(2,ℝ)) • w)
  change _ = dist (P • z) ((a : SL(2,ℝ)) • w) at ha
  have hI := UpperHalfPlane.dist_log_im_le z q
  rw [he,←ha,Real.dist_eq] at hI
  have hq' : Real.log q.im ≤ 0 := Real.log_nonpos q.im_pos.le hq
  have hAbs := le_abs_self (Real.log z.im - Real.log q.im)
  linarith

omit [IsCancelSMul Γ ℍ] in
/-- A point at logarithmic height d cannot leave the actual open unit cusp
within distance less than d in the original quotient metric. -/
theorem actual_unit_cusp_log_height_le_dist_outside (P : SL(2,ℝ)) (γ : Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (z : ℍ) (y : OrbitSurface Γ)
    (hy : y ∉ OrbitSurface.projection Γ '' ((fun v : ℍ => P • v) '' horoballStrip 1 1)) :
    Real.log z.im ≤ dist (OrbitSurface.projection Γ (P • z)) y := by
  obtain ⟨w, rfl⟩ := OrbitSurface.projection_surjective Γ y
  exact log_height_le_dist_outside_unit_cusp Γ P γ hForm z w hy

omit [IsCancelSMul Γ ℍ] in
/-- The shortest quotient displacement to the vertical foot is exactly log
height, even allowing all lifts of the foot in the surface orbit metric. -/
theorem actual_unit_cusp_dist_eq_log_height (P : SL(2,ℝ)) (γ : Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (z : ℍ) (hz : 1 < z.im)
    (hFoot : physicalHorocyclePoint Γ P 1 (by norm_num) z.re ∉
      OrbitSurface.projection Γ '' ((fun w : ℍ => P • w) '' horoballStrip 1 1)) :
    dist (OrbitSurface.projection Γ (P • z))
      (physicalHorocyclePoint Γ P 1 (by norm_num) z.re) = Real.log z.im := by
  let w : ℍ := ⟨⟨z.re,1⟩, by norm_num⟩
  change dist (OrbitSurface.projection Γ (P • z)) (OrbitSurface.projection Γ (P • w)) = _
  apply le_antisymm ?_ (log_height_le_dist_outside_unit_cusp Γ P γ hForm z (P • w) hFoot)
  have hv := UpperHalfPlane.dist_of_re_eq (z := z) (w := w) rfl
  have h := OrbitSurface.dist_projection_le Γ (P • z) (P • w)
  rw [(isometry_smul ℍ P).dist_eq, hv, Real.dist_eq, show w.im = 1 from rfl,
    Real.log_one,sub_zero,abs_of_nonneg (Real.log_nonneg hz.le)] at h
  exact h

omit [IsCancelSMul Γ ℍ] in
/-- Equality at the physical depth forces the outside point to be the
vertical foot. The minimizing lift cannot have a different horizontal
coordinate or a height below the true unit horocycle. -/
theorem actual_unit_cusp_unique_foot_of_dist_eq (P : SL(2,ℝ)) (γ : Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (z : ℍ) (hz : 1 < z.im) (y : OrbitSurface Γ)
    (hy : y ∉ OrbitSurface.projection Γ '' ((fun v : ℍ => P • v) '' horoballStrip 1 1))
    (hDist : dist (OrbitSurface.projection Γ (P • z)) y = Real.log z.im) :
    y = physicalHorocyclePoint Γ P 1 (by norm_num) z.re := by
  obtain ⟨w,rfl⟩ := OrbitSurface.projection_surjective Γ y
  obtain ⟨a,ha⟩ := OrbitSurface.exists_dist_projection_eq Γ (P • z) w
  let q := P⁻¹ • ((a : SL(2,ℝ)) • w)
  have hq : q.im ≤ 1 := by
    by_contra! hq
    apply hy
    rw [actual_unit_cusp_period_image Γ P γ hForm]
    refine ⟨P • q,⟨q,hq,rfl⟩,?_⟩
    dsimp only [q]
    rw [smul_inv_smul]
    exact OrbitSurface.projection_smul Γ a w
  have he : dist z q = dist (P • z) ((a : SL(2,ℝ)) • w) := by
    simpa only [q,inv_smul_smul] using (isometry_smul ℍ P⁻¹).dist_eq (P • z) ((a : SL(2,ℝ)) • w)
  have hEq : dist z q = Real.log z.im := he.trans (ha.symm.trans hDist)
  have hl := UpperHalfPlane.dist_log_im_le z q
  rw [Real.dist_eq,hEq] at hl
  have hlog : 0 ≤ Real.log q.im := by linarith [le_abs_self (Real.log z.im - Real.log q.im)]
  have hqOne : q.im = 1 := le_antisymm hq ((Real.log_nonneg_iff q.im_pos).mp hlog)
  let foot : ℍ := ⟨⟨z.re,1⟩,by norm_num⟩
  have hFoot : dist z foot = Real.log z.im := by
    rw [UpperHalfPlane.dist_of_re_eq (z := z) (w := foot) rfl, Real.dist_eq,
      show foot.im = 1 from rfl,Real.log_one,sub_zero,abs_of_nonneg (Real.log_nonneg hz.le)]
  have hc := congrArg Real.cosh (hEq.trans hFoot.symm)
  rw [UpperHalfPlane.cosh_dist',UpperHalfPlane.cosh_dist',hqOne] at hc
  have hd : 2*z.im*1 ≠ 0 := by positivity
  change _ / (2*z.im*1) = _ / (2*z.im*1) at hc
  have hn := (div_left_inj' hd).mp hc
  change (z.re-q.re)^2 + z.im^2 + 1^2 = (z.re-z.re)^2 + z.im^2 + 1^2 at hn
  have hRe : q.re = z.re := by
    have hSq : (z.re-q.re)^2 = 0 := by
      nlinarith only [hn]
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hSq)).symm
  have hQF : q = foot := UpperHalfPlane.ext_re_im hRe hqOne
  change OrbitSurface.projection Γ w = OrbitSurface.projection Γ (P • foot)
  rw [←hQF,show P • q = (a : SL(2,ℝ)) • w by
    dsimp only [q]
    rw [smul_inv_smul]]
  exact (OrbitSurface.projection_smul Γ a w).symm

omit [IsCancelSMul Γ ℍ] in
/-- The actual canonical vertical projection is the unique nearest
point in the retained closed core, also for a surface of infinite area. -/
theorem actual_unit_cusp_projection_nearest_unique
    (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
    (P : ParabolicCuspClass Γ → SL(2,ℝ)) (T : OrbitSurface Γ → OrbitSurface Γ)
    (hFrame : ∀ c, inFrame (P c) (g c).val = unipotent 1 ∨
      inFrame (P c) (g c).val = -unipotent 1)
    (hVert : ∀ c z, z ∈ horoballStrip 1 1 →
      T (OrbitSurface.projection Γ (P c • z)) = physicalHorocyclePoint Γ (P c) 1 (by norm_num) z.re)
    (hId : ∀ x, (∀ c, x ∉ OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1)) →
      T x = x)
    (hRange : range T = (⋃ c, OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1))ᶜ) :
    ∀ x y, y ∈ range T → dist x (T x) ≤ dist x y ∧ (dist x y = dist x (T x) → y = T x) := by
  intro x y hy
  let C (c : ParabolicCuspClass Γ) := OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1)
  by_cases hx : x ∈ ⋃ c, C c
  · obtain ⟨c,_,⟨z,hz,rfl⟩,rfl⟩ := mem_iUnion.mp hx
    have hT := mem_range_self (f := T) (OrbitSurface.projection Γ (P c • z))
    rw [hRange,hVert c z hz] at hT
    rw [hRange] at hy
    have hDist := actual_unit_cusp_dist_eq_log_height Γ (P c) (g c).val (hFrame c) z hz.2
      (fun h => hT (mem_iUnion.mpr ⟨c,h⟩))
    rw [hVert c z hz,hDist]
    have hy' : y ∉ C c := fun h => hy (mem_iUnion.mpr ⟨c,h⟩)
    exact ⟨actual_unit_cusp_log_height_le_dist_outside Γ (P c) (g c).val (hFrame c) z y hy',
      actual_unit_cusp_unique_foot_of_dist_eq Γ (P c) (g c).val (hFrame c) z hz.2 y hy'⟩
  · rw [hId x (fun c hc => hx (mem_iUnion.mpr ⟨c,hc⟩)),dist_self]
    exact ⟨dist_nonneg,fun h => (dist_eq_zero.mp h).symm⟩

omit [IsCancelSMul Γ ℍ] in
/-- The exact depth event is a union of actual deeper horoballs,
also on infinite-area surfaces. -/
theorem actual_unit_cusp_displacement_superlevel
    (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
    (P : ParabolicCuspClass Γ → SL(2,ℝ)) (T : OrbitSurface Γ → OrbitSurface Γ)
    (hFrame : ∀ c, inFrame (P c) (g c).val = unipotent 1 ∨
      inFrame (P c) (g c).val = -unipotent 1)
    (hVertical : ∀ c z, z ∈ horoballStrip 1 1 →
      T (OrbitSurface.projection Γ (P c • z)) = physicalHorocyclePoint Γ (P c) 1 (by norm_num) z.re)
    (hId : ∀ x, (∀ c, x ∉ OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1)) →
      T x = x)
    (hRange : range T = (⋃ c, OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1))ᶜ)
    (u : ℝ) (hu : 0 ≤ u) :
    {x | u < dist x (T x)} =
      ⋃ c, OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 (Real.exp u)) := by
  let C (c : ParabolicCuspClass Γ) (Y : ℝ) :=
    OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 Y)
  have hY : 1 ≤ Real.exp u := by simpa only [Real.exp_zero] using Real.exp_monotone hu
  have hVert (c) (z : ℍ) (hz : z ∈ horoballStrip 1 1) :
      dist (OrbitSurface.projection Γ (P c • z)) (T (OrbitSurface.projection Γ (P c • z))) = Real.log z.im := by
    have hx : T (OrbitSurface.projection Γ (P c • z)) ∈ range T := mem_range_self _
    rw [hRange] at hx
    have hFoot : T (OrbitSurface.projection Γ (P c • z)) ∉ C c 1 := fun hc => hx (mem_iUnion.mpr ⟨c,hc⟩)
    rw [hVertical c z hz] at hFoot ⊢
    exact actual_unit_cusp_dist_eq_log_height Γ (P c) (g c).val (hFrame c) z hz.2 hFoot
  ext x
  constructor
  · intro hx
    have hm : x ∈ ⋃ c, C c 1 := by
      by_contra h
      have he := hId x (fun c hc => h (mem_iUnion.mpr ⟨c,hc⟩))
      change u < dist x (T x) at hx
      rw [he,dist_self] at hx
      exact hu.not_gt hx
    obtain ⟨c,_,⟨z,hz,rfl⟩,rfl⟩ := mem_iUnion.mp hm
    refine mem_iUnion.mpr ⟨c,_,⟨z,⟨hz.1,?_⟩,rfl⟩,rfl⟩
    change u < dist (OrbitSurface.projection Γ (P c • z)) (T (OrbitSurface.projection Γ (P c • z))) at hx
    exact (Real.lt_log_iff_exp_lt z.im_pos).mp ((hVert c z hz) ▸ hx)
  · rintro hx
    obtain ⟨c,_,⟨z,hz,rfl⟩,rfl⟩ := mem_iUnion.mp hx
    change u < dist (OrbitSurface.projection Γ (P c • z)) (T (OrbitSurface.projection Γ (P c • z)))
    rw [hVert c z ⟨hz.1,hY.trans_lt hz.2⟩]
    exact (Real.lt_log_iff_exp_lt z.im_pos).mpr hz.2

/-- Exact area tail of the canonical vertical displacement for every actual
cusp on a finite-cusp quotient. Multiplying by reciprocal total area gives
the uniform-root conditional probability. -/
theorem actual_complete_unit_cusp_framed_displacement_tail [Fintype (ParabolicCuspClass Γ)] :
    ∃ (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
      (P : ParabolicCuspClass Γ → SL(2,ℝ)) (T : OrbitSurface Γ → OrbitSurface Γ),
      (∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c) ∧
      (∀ c, inFrame (P c) (g c).val = unipotent 1 ∨ inFrame (P c) (g c).val = -unipotent 1) ∧
      Measurable T ∧
      (∀ c z, z ∈ horoballStrip 1 1 →
        T (OrbitSurface.projection Γ (P c • z)) = physicalHorocyclePoint Γ (P c) 1 (by norm_num) z.re) ∧
      (∀ x, (∀ c, x ∉ OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1)) → T x = x) ∧
      range T = (⋃ c, OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1))ᶜ ∧
      (∀ x, infDist x (range T) = dist x (T x)) ∧
      (∀ u : ℝ, 0 ≤ u → OrbitSurface.area Γ {x | u < dist x (T x)} =
        (Fintype.card (ParabolicCuspClass Γ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-u))) ∧
      (∀ u : ℝ, 0 ≤ u → ((OrbitSurface.area Γ univ)⁻¹ • OrbitSurface.area Γ) {x | u < dist x (T x)} =
        ((Fintype.card (ParabolicCuspClass Γ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-u))) /
          OrbitSurface.area Γ univ) ∧
      Measure.map T (OrbitSurface.area Γ) =
        (OrbitSurface.area Γ).restrict (range T) +
          Measure.sum (fun c => physicalHorocycleArclength Γ (P c) 1 1 (by norm_num)) := by
  classical
  obtain ⟨g,P,hClass,hFrame,T,hT,hVertical,hId,hRange,_,hArea⟩ := actual_complete_unit_cusp_projection_area Γ
  refine ⟨g,P,T,hClass,hFrame,hT,hVertical,hId,hRange,?_,?_⟩
  · intro x
    apply le_antisymm (infDist_le_dist_of_mem (mem_range_self x))
    apply (le_infDist ⟨T x,mem_range_self x⟩).mpr
    intro y hy
    exact (actual_unit_cusp_projection_nearest_unique Γ g P T hFrame hVertical hId hRange x y hy).1
  have hTailArea : ∀ u : ℝ, 0 ≤ u → OrbitSurface.area Γ {x | u < dist x (T x)} =
      (Fintype.card (ParabolicCuspClass Γ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-u)) := by
    intro u hu
    let C (c : ParabolicCuspClass Γ) (Y : ℝ) :=
      OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 Y)
    have hY : 1 ≤ Real.exp u := by simpa only [Real.exp_zero] using Real.exp_monotone hu
    have hSub (c) : C c (Real.exp u) ⊆ C c 1 := image_mono (image_mono (fun _ hz => ⟨hz.1,hY.trans_lt hz.2⟩))
    have hInj (c) := actual_unit_cusp_period_injective Γ (P c) (g c).val (g c).property (hFrame c)
    have hDis : Pairwise (Disjoint on (fun c => C c (Real.exp u))) := by
      intro c d hcd
      have hDistinct : ¬ ∃ b : Γ, (g d).val = b * (g c).val * b⁻¹ ∨ (g d).val = b * (g c).val⁻¹ * b⁻¹ := by
        intro he
        have h := (parabolicCuspClass_eq_iff Γ (g c) (g d)).mpr he
        rw [hClass c,hClass d] at h
        exact hcd h
      exact (actual_distinct_unit_cusp_disjoint Γ (P c) (P d) _ _ (g c).property (g d).property
        (hFrame c) (hFrame d) hDistinct).mono (hSub c) (hSub d)
    have hTail : {x | u < dist x (T x)} = ⋃ c, C c (Real.exp u) :=
      actual_unit_cusp_displacement_superlevel Γ g P T hFrame hVertical hId hRange u hu
    have hStripSub : horoballStrip 1 (Real.exp u) ⊆ horoballStrip 1 1 :=
      fun _ hz => ⟨hz.1,hY.trans_lt hz.2⟩
    have hFrameSet (c) : MeasurableSet ((fun z : ℍ => P c • z) '' horoballStrip 1 (Real.exp u)) :=
      (Homeomorph.smul (P c) : ℍ ≃ₜ ℍ).measurableEmbedding.measurableSet_image.mpr
        (measurableSet_horoballStrip _ _)
    have hMeas (c) : MeasurableSet (C c (Real.exp u)) :=
      (hFrameSet c).image_of_continuousOn_injOn (OrbitSurface.continuous_projection Γ).continuousOn
        ((hInj c).mono (image_mono hStripSub))
    have hArea (c) : OrbitSurface.area Γ (C c (Real.exp u)) = ENNReal.ofReal (Real.exp (-u)) := by
      dsimp only [C]
      rw [OrbitSurface.area_image Γ (hFrameSet c) ((hInj c).mono (image_mono hStripSub))]
      change volume ((Matrix.SpecialLinearGroup.mapGL ℝ (P c)) • horoballStrip 1 (Real.exp u)) = _
      rw [measure_smul,volume_horoballStrip _ _ (Real.exp_pos u),Real.exp_neg,one_div]
    rw [hTail,measure_iUnion hDis hMeas]
    simp only [hArea,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine ⟨hTailArea,?_,?_⟩
  · intro u hu
    rw [Measure.smul_apply,smul_eq_mul,hTailArea u hu,mul_comm,div_eq_mul_inv]
  · rwa [hRange]

/-- The original displacement API, obtained from the same framed projection. -/
theorem actual_complete_unit_cusp_displacement_tail [Fintype (ParabolicCuspClass Γ)] :
    ∃ (P : ParabolicCuspClass Γ → SL(2,ℝ)) (T : OrbitSurface Γ → OrbitSurface Γ),
      Measurable T ∧
      (∀ c z, z ∈ horoballStrip 1 1 →
        T (OrbitSurface.projection Γ (P c • z)) = physicalHorocyclePoint Γ (P c) 1 (by norm_num) z.re) ∧
      (∀ x, (∀ c, x ∉ OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1)) → T x = x) ∧
      range T = (⋃ c, OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1))ᶜ ∧
      (∀ x, infDist x (range T) = dist x (T x)) ∧
      (∀ u : ℝ, 0 ≤ u → OrbitSurface.area Γ {x | u < dist x (T x)} =
        (Fintype.card (ParabolicCuspClass Γ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-u))) ∧
      (∀ u : ℝ, 0 ≤ u → ((OrbitSurface.area Γ univ)⁻¹ • OrbitSurface.area Γ) {x | u < dist x (T x)} =
        ((Fintype.card (ParabolicCuspClass Γ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-u))) /
          OrbitSurface.area Γ univ) := by
  obtain ⟨_,P,T,_,_,hT,hVertical,hId,hRange,hDist,hArea,hNorm,_⟩ :=
    actual_complete_unit_cusp_framed_displacement_tail Γ
  exact ⟨P,T,hT,hVertical,hId,hRange,hDist,hArea,hNorm⟩

end WP.Geometry.HyperbolicCusps
