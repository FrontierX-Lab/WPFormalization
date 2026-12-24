import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedBoundaryNull
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedContourArcArea

/-! Angular area on a positive window of the actual original red bottom. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving.Joint

private theorem volume_preimage_origin_frame (P : SL(2,ℝ)) (W : Set ℍ) :
    volume ((fun z : ℍ => P⁻¹ • z) ⁻¹' W) = volume W := by
  have hSW : (fun z : ℍ => P⁻¹ • z) ⁻¹' W = (fun z : ℍ => P • z) '' W := by
    ext z
    constructor
    · intro hz
      exact ⟨P⁻¹ • z,hz,smul_inv_smul _ _⟩
    · rintro ⟨w,hw,rfl⟩
      change P⁻¹ • (P • w) ∈ W
      rwa [inv_smul_smul]
  rw [hSW]
  change volume ((Matrix.SpecialLinearGroup.mapGL ℝ P) • W) = _
  exact measure_smul volume _ _

/-- On a positive physical circle window, the angular integral gives the
exact hyperbolic area above every vertical depth. -/
theorem developedAbove_volume_of_physical_arc_circle (M : SL(2,ℝ)) (hM : M 1 0 ≠ 0)
    (f : ℝ → ℝ) (u v : ℝ) (huv : u < v) (hPos : ∀ x ∈ Ioo u v, 0 < f x)
    (hArc : ∀ x ∈ Ioo u v, (M 1 0*x+M 1 1)^2+(M 1 0*f x)^2 = 1) :
    let c := -(M 1 1)/(M 1 0)
    let R := 1/|M 1 0|
    ∃ α β : ℝ, 0 ≤ α ∧ α ≤ β ∧ β ≤ Real.pi ∧
      redArcAbscissas c R α β = Ioo u v ∧ EqOn f (redArcBottom c R) (Ioo u v) ∧
      ∀ d : ℝ, volume (developedAbove f (Ioo u v) d) =
        ENNReal.ofReal (Real.exp (-d)) * ENNReal.ofReal (β-α) := by
  intro c R
  have hR : 0 < R := one_div_pos.mpr (abs_pos.mpr hM)
  have hSq (x : ℝ) (hx : x ∈ Ioo u v) : f x ^ 2 = R^2-(x-c)^2 := by
    have h := hArc x hx
    change (M 1 0*x+M 1 1)^2+(M 1 0*f x)^2 = 1 at h
    have hR' : R^2 = 1/(M 1 0)^2 := by
      unfold R
      rw [div_pow,one_pow,sq_abs]
    have hc : M 1 0 ≠ 0 := hM
    apply mul_right_cancel₀ (pow_ne_zero 2 hc)
    calc
      _ = 1-(M 1 0*x+M 1 1)^2 := by nlinarith only [h]
      _ = _ := by
        rw [hR']
        dsimp [c]
        field_simp [hc]
        ring
  have hInside : Ioo u v ⊆ Ioo (c-R) (c+R) := by
    intro x hx
    have hp : 0 < f x := hPos x hx
    have hAbs : |x-c| < R := by
      apply (sq_lt_sq₀ (abs_nonneg _) hR.le).mp
      rw [sq_abs]
      linarith only [hSq x hx,sq_pos_of_pos hp]
    obtain ⟨hL,hU⟩ := abs_lt.mp hAbs
    exact ⟨by linarith only [hL],by linarith only [hU]⟩
  obtain ⟨hL,hU⟩ := (Ioo_subset_Ioo_iff huv).mp hInside
  let α := Real.arccos ((v-c)/R)
  let β := Real.arccos ((u-c)/R)
  have hCos (x : ℝ) (hx₁ : c-R ≤ x) (hx₂ : x ≤ c+R) :
      c+R*Real.cos (Real.arccos ((x-c)/R)) = x := by
    rw [Real.cos_arccos ((le_div_iff₀ hR).mpr (by linarith only [hx₁]))
      ((div_le_iff₀ hR).mpr (by linarith only [hx₂]))]
    field_simp [hR.ne']
    ring
  have hα : 0 ≤ α := Real.arccos_nonneg _
  have hβ : β ≤ Real.pi := Real.arccos_le_pi _
  have hOrder : α ≤ β := Real.antitone_arccos (div_le_div_of_nonneg_right
    (sub_le_sub_right huv.le _) hR.le)
  have hWindow : redArcAbscissas c R α β = Ioo u v := by
    unfold redArcAbscissas
    rw [hCos u hL (huv.le.trans hU),hCos v (hL.trans huv.le) hU]
  have hBottom : EqOn (f) (redArcBottom c R) (Ioo u v) := by
    intro x hx
    change f x = Real.sqrt (R^2-(x-c)^2)
    rw [←hSq x hx,Real.sqrt_sq (hPos x hx).le]
  refine ⟨α,β,hα,hOrder,hβ,hWindow,hBottom,?_⟩
  intro d
  have hSet : developedAbove (f) (Ioo u v) d =
      developedAbove (redArcBottom c R) (redArcAbscissas c R α β) d := by
    rw [hWindow]
    ext z
    change (z.re ∈ Ioo u v ∧ f z.re * Real.exp d < z.im) ↔
      (z.re ∈ Ioo u v ∧ redArcBottom c R z.re * Real.exp d < z.im)
    exact and_congr_right (fun hz => by rw [hBottom hz])
  rw [hSet,volume_developed_redArc c R α β d hR hα hOrder hβ]

/-- Every window between the actual red-circle crossings has the
original angular area and the full exponential vertical tail. -/
theorem actual_origin_red_arc_area_on_window
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (P : SL(2,ℝ)) (p : Γ) (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (l r h : ℝ) (hh : 0 < h) :
    ∃ breaks : Finset ℝ, ∀ u v, u < v → Ioo u v ⊆ Icc l r →
      Disjoint (Ioo u v) (↑breaks : Set ℝ) →
      (∀ x ∈ Ioo u v, h < originRedHeight Γ P x) →
      ∃ a : Γ, let M := inFrame P (a : SL(2,ℝ))
        let c := -(M 1 1)/(M 1 0)
        let R := 1/|M 1 0|
        M 1 0 ≠ 0 ∧ ∃ α β : ℝ, 0 ≤ α ∧ α ≤ β ∧ β ≤ Real.pi ∧
          redArcAbscissas c R α β = Ioo u v ∧
          EqOn (originRedHeight Γ P) (redArcBottom c R) (Ioo u v) ∧
          ∀ d : ℝ, volume (developedAbove (originRedHeight Γ P) (Ioo u v) d) =
            ENNReal.ofReal (Real.exp (-d)) * ENNReal.ofReal (β-α) := by
  obtain ⟨B,hB⟩ := actual_origin_redHeight_piecewise_circle_on_window Γ P p hp hForm l r h hh
  refine ⟨B,?_⟩
  intro u v huv hIn hDis hPos
  obtain ⟨a,ha,hArc⟩ := hB u v huv hIn hDis hPos
  refine ⟨a,ha,?_⟩
  exact developedAbove_volume_of_physical_arc_circle _ ha (originRedHeight Γ P) u v huv
    (fun x hx => hh.trans (hPos x hx)) (fun x hx => (hArc x hx).2)

/-- A measurable physical window inside the original half-open period
has its original normalized upstairs area above any nonnegative depth. -/
theorem finiteOrigin_actual_fullArea_developed_window_probability
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (E : Set ℝ) (hE : MeasurableSet E) (hIn : E ⊆ Ico (0:ℝ) 1) (d : ℝ) (hd : 0 ≤ d) :
    let R := F.realize t
    let Γ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let Λ := finiteCofiniteGroup F t
    let W := developedAbove (originRedHeight Γ P) E d
    fullAreaUpstairsKernel Λ {z | P⁻¹ • finiteOriginLift F (t,z) ∈ W} =
      (area Λ.val univ)⁻¹ * volume W := by
  intro R Γ P Λ W
  let : DiscreteTopology Γ := R.cusps.discrete
  let : IsCancelSMul Γ ℍ := R.cusps.free
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  let S : Set ℍ := (fun z : ℍ => P⁻¹ • z) ⁻¹' W
  have hW : MeasurableSet W := measurableSet_developedAbove
    (measurable_originRedHeight Γ P p hp hForm) hE d
  have hS : MeasurableSet S := hW.preimage (isometry_smul ℍ P⁻¹).continuous.measurable
  have hSub : S ⊆ originSectionRegion Γ P := by
    intro z hz
    let q : ℍ := P⁻¹ • z
    change q ∈ W at hz
    have hPos := originRedHeight_nonnegative Γ P p hp hForm q.re
    have hLe : originRedHeight Γ P q.re ≤ originRedHeight Γ P q.re * Real.exp d := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hd) hPos
    have hMem := originSectionRegion_of_above_redHeight Γ P p hp hForm (hIn hz.1)
      (hLe.trans_lt hz.2)
    exact (smul_inv_smul P z) ▸ hMem
  have hV : volume S = volume W := volume_preimage_origin_frame P W
  have hLift : Measurable (fun z => finiteOriginLift F (t,z)) :=
    (measurable_finiteOriginLift F).comp (measurable_const.prodMk measurable_id)
  change fullAreaUpstairsKernel Λ ((fun z => finiteOriginLift F (t,z)) ⁻¹' S) = _
  rw [← Measure.map_apply hLift hS,fullAreaUpstairsKernel_map_finiteOriginLift,
    Measure.smul_apply,Measure.restrict_apply hS,inter_eq_self_of_subset_left hSub,hV]
  rfl

/-- On the same original full-area sample as (Y.13), a positive
one-period window has the physical angular mass and vertical tail. -/
theorem finiteOrigin_actual_red_arc_probability_on_window
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (l r h : ℝ) (hh : 0 < h) :
    let R := F.realize t
    let Γ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let Λ := finiteCofiniteGroup F t
    ∃ breaks : Finset ℝ, ∀ u v, u < v → Ioo u v ⊆ Icc l r → Ioo u v ⊆ Ico (0:ℝ) 1 →
      Disjoint (Ioo u v) (↑breaks : Set ℝ) →
      (∀ x ∈ Ioo u v, h < originRedHeight Γ P x) →
      ∃ a : Γ, let M := inFrame P (a : SL(2,ℝ))
        let c := -(M 1 1)/(M 1 0)
        let ρ := 1/|M 1 0|
        M 1 0 ≠ 0 ∧ ∃ α β : ℝ, 0 ≤ α ∧ α ≤ β ∧ β ≤ Real.pi ∧
          redArcAbscissas c ρ α β = Ioo u v ∧
          EqOn (originRedHeight Γ P) (redArcBottom c ρ) (Ioo u v) ∧
          ∀ d : ℝ, 0 ≤ d →
            fullAreaUpstairsKernel Λ {z | P⁻¹ • finiteOriginLift F (t,z) ∈
              developedAbove (originRedHeight Γ P) (Ioo u v) d} =
                (area Λ.val univ)⁻¹ * (ENNReal.ofReal (Real.exp (-d)) * ENNReal.ofReal (β-α)) := by
  intro R Γ P Λ
  let : DiscreteTopology Γ := R.cusps.discrete
  let : IsCancelSMul Γ ℍ := R.cusps.free
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  obtain ⟨B,hB⟩ := actual_origin_red_arc_area_on_window Γ P p hp hForm l r h hh
  refine ⟨B,?_⟩
  intro u v huv hIn hPeriod hDis hPos
  obtain ⟨a,ha,α,β,hα,hOrder,hβ,hWindow,hBottom,hVol⟩ := hB u v huv hIn hDis hPos
  refine ⟨a,ha,α,β,hα,hOrder,hβ,hWindow,hBottom,?_⟩
  intro d hd
  rw [finiteOrigin_actual_fullArea_developed_window_probability F t (Ioo u v)
    measurableSet_Ioo hPeriod d hd,hVol d]

/-- The true full-area point has an exact exponential vertical-depth
tail on the whole original half-open origin period. -/
theorem finiteOrigin_actual_fullArea_height_threshold_tail
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    let R := F.realize t
    let Γ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let Λ := finiteCofiniteGroup F t
    ∀ d ≥ 0, fullAreaUpstairsKernel Λ {z |
      let w := P⁻¹ • finiteOriginLift F (t,z)
      originRedHeight Γ P w.re * Real.exp d < w.im} =
        ENNReal.ofReal (Real.exp (-d)) := by
  intro R Γ P Λ d hd
  let : DiscreteTopology Γ := R.cusps.discrete
  let : IsCancelSMul Γ ℍ := R.cusps.free
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  let S := originSectionRegion Γ P
  let W (d : ℝ) := developedAbove (originRedHeight Γ P) (Ico (0:ℝ) 1) d
  let U (d : ℝ) : Set ℍ := (fun z : ℍ => P⁻¹ • z) ⁻¹' W d
  let lower : Set ℍ := {q | q.im = originRedHeight Γ P q.re}
  let μ := fullAreaUpstairsKernel Λ
  let lift (z : ℍ) := finiteOriginLift F (t,z)
  let mass := (area Λ.val univ)⁻¹
  have hBorel := measurable_originRedHeight Γ P p hp hForm
  have hU (d : ℝ) : MeasurableSet (U d) :=
    (measurableSet_developedAbove hBorel measurableSet_Ico d).preimage
      (isometry_smul ℍ P⁻¹).continuous.measurable
  have hUS (d : ℝ) (hd : 0 ≤ d) : U d ⊆ S := by
    intro z hz
    let q : ℍ := P⁻¹ • z
    change q ∈ W d at hz
    have hPos := originRedHeight_nonnegative Γ P p hp hForm q.re
    have hLe : originRedHeight Γ P q.re ≤ originRedHeight Γ P q.re * Real.exp d := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hd) hPos
    have hMem := originSectionRegion_of_above_redHeight Γ P p hp hForm hz.1
      (hLe.trans_lt hz.2)
    exact (smul_inv_smul P z) ▸ hMem
  have hLower : S \ U 0 ⊆ (fun z : ℍ => P⁻¹ • z) ⁻¹' lower := by
    intro z ⟨hz,hzU⟩
    let q : ℍ := P⁻¹ • z
    have hq (a : Γ) : inFrame P (a : SL(2,ℝ)) • q = P⁻¹ • (a • z) := by
      simp only [q,inFrame,mul_smul,smul_inv_smul]
      rfl
    have hCell : q ∈ originHeightCell Γ P := by
      intro a
      rw [hq]
      exact hz.2.1 a
    have hY : originRedHeight Γ P q.re ≤ q.im :=
      (originHeightCell_mem_iff_redHeight Γ P p hp hForm q).mp hCell
    change q.im = originRedHeight Γ P q.re
    apply le_antisymm _ hY
    by_contra! hStrict
    apply hzU
    change q.re ∈ Ico 0 1 ∧ originRedHeight Γ P q.re * Real.exp 0 < q.im
    exact ⟨hz.1,by simpa only [Real.exp_zero,mul_one] using hStrict⟩
  have hNull : volume (S \ U 0) = 0 := measure_mono_null hLower
    ((volume_preimage_origin_frame P lower).trans (actual_originRedHeight_graph_volume_zero Γ P p hp hForm))
  have hV₀ : volume (W 0) = volume S := by
    rw [←volume_preimage_origin_frame P (W 0)]
    exact measure_congr ((hUS 0 le_rfl).eventuallySubset.antisymm (ae_le_set.mpr hNull))
  have hLift : Measurable lift :=
    (measurable_finiteOriginLift F).comp (measurable_const.prodMk measurable_id)
  have hPush : μ.map lift = mass • (volume : Measure ℍ).restrict S :=
    fullAreaUpstairsKernel_map_finiteOriginLift F t
  have hMass : mass * volume S = 1 := by
    have he := congrArg (fun m : Measure ℍ => m univ) hPush
    have : IsProbabilityMeasure μ := inferInstance
    rw [Measure.map_apply hLift MeasurableSet.univ,preimage_univ,measure_univ,
      Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter] at he
    exact he.symm
  have hEvent : {z | let w := P⁻¹ • lift z
      originRedHeight Γ P w.re * Real.exp d < w.im} = lift ⁻¹' U d := by
    ext z
    have hz := finiteOriginLift_mem_originSection F (t,z)
    change _ ↔ (P⁻¹ • lift z).re ∈ Ico 0 1 ∧ _
    exact ⟨fun h => ⟨hz.1,h⟩,fun h => h.2⟩
  change μ _ = _
  rw [hEvent,←Measure.map_apply hLift (hU d),hPush,Measure.smul_apply,
    Measure.restrict_apply (hU d),inter_eq_self_of_subset_left (hUS d hd)]
  change mass * volume (U d) = _
  rw [volume_preimage_origin_frame P (W d)]
  change mass * volume (developedAbove (originRedHeight Γ P) (Ico 0 1) d) = _
  rw [volume_developedAbove_tail_of_measurable _ _ d hBorel measurableSet_Ico]
  change mass * (ENNReal.ofReal (Real.exp (-d)) * volume (W 0)) = _
  rw [hV₀,mul_left_comm mass,hMass,mul_one]

/-- The vertical depth uses the genuine lower graph of the original
origin development, evaluated on the same full-area lift. -/
def finiteOriginVerticalDepth (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (z : ℍ) : ℝ :=
  let R := F.realize t
  let P := finiteOriginUnitFrame t R
  let w := P⁻¹ • finiteOriginLift F (t,z)
  Real.log w.im - Real.log (originRedHeight R.cusps.lift.group P w.re)

/-- The original developed point has a positive red bottom almost
surely. Its vertical distance to that bottom has exactly the source
exponential tail under the actual full-area marginal of (Y.13). -/
theorem finiteOrigin_actual_fullArea_vertical_depth_law
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    let R := F.realize t
    let Γ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let μ := fullAreaUpstairsKernel (finiteCofiniteGroup F t)
    Measurable (finiteOriginVerticalDepth F t) ∧
      (∀ᵐ z ∂μ, let w := P⁻¹ • finiteOriginLift F (t,z)
        ∃ b : ℍ, b.re = w.re ∧ b.im = originRedHeight Γ P w.re ∧
          finiteOriginVerticalDepth F t z = dist w b) ∧
      ∀ d ≥ 0, μ {z | d < finiteOriginVerticalDepth F t z} =
        ENNReal.ofReal (Real.exp (-d)) := by
  intro R Γ P μ
  let : DiscreteTopology Γ := R.cusps.discrete
  let : IsCancelSMul Γ ℍ := R.cusps.free
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  let w (z : ℍ) := P⁻¹ • finiteOriginLift F (t,z)
  let b (z : ℍ) := originRedHeight Γ P (w z).re
  let depth (z : ℍ) := finiteOriginVerticalDepth F t z
  have hw : Measurable w := (isometry_smul ℍ P⁻¹).continuous.measurable.comp
    ((measurable_finiteOriginLift F).comp (measurable_const.prodMk measurable_id))
  have hb : Measurable b := (measurable_originRedHeight Γ P p hp hForm).comp
    (UpperHalfPlane.continuous_re.measurable.comp hw)
  have hy : Measurable (fun z => (w z).im) :=
    UpperHalfPlane.continuous_im.measurable.comp hw
  have hDepth : Measurable depth := (Real.measurable_log.comp hy).sub (Real.measurable_log.comp hb)
  have hThreshold (d : ℝ) (hd : 0 ≤ d) :
      μ {z | b z * Real.exp d < (w z).im} = ENNReal.ofReal (Real.exp (-d)) :=
    finiteOrigin_actual_fullArea_height_threshold_tail F t d hd
  have hPos : ∀ᵐ z ∂μ, 0 < b z := by
    apply ae_iff.mpr
    apply le_antisymm _ bot_le
    have he : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have he' : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(n:ℝ)))) atTop (𝓝 0) := by
      change Tendsto (ENNReal.ofReal ∘ fun n : ℕ => Real.exp (-(n:ℝ))) atTop (𝓝 0)
      have hc := ENNReal.continuous_ofReal.continuousAt (x := (0:ℝ))
      rw [ContinuousAt,ENNReal.ofReal_zero] at hc
      exact hc.comp he
    apply ge_of_tendsto he'
    exact Eventually.of_forall fun n => calc
      μ {z | ¬ 0 < b z} ≤ μ {z | b z * Real.exp (n:ℝ) < (w z).im} := by
        apply measure_mono
        intro z hz
        exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hz)
          (Real.exp_pos _).le).trans_lt (w z).im_pos
      _ = _ := hThreshold (n:ℝ) (Nat.cast_nonneg n)
  have hStrict : ∀ᵐ z ∂μ, b z < (w z).im := by
    have : IsProbabilityMeasure μ := inferInstance
    have hBorel : MeasurableSet {z : ℍ | b z < (w z).im} := measurableSet_lt hb hy
    have hOne : μ {z | b z < (w z).im} = 1 := by
      simpa only [Real.exp_zero,mul_one,neg_zero,ENNReal.ofReal_one] using hThreshold 0 le_rfl
    apply ae_iff.mpr
    change μ {z | b z < (w z).im}ᶜ = 0
    rw [measure_compl hBorel (by rw [hOne]; exact ENNReal.one_ne_top),measure_univ,hOne,tsub_self]
  refine ⟨hDepth,?_,?_⟩
  · filter_upwards [hPos,hStrict] with z hz hStrict'
    exact ⟨⟨⟨(w z).re,b z⟩,hz⟩,rfl,rfl,
      (dist_developed_vertical (originRedHeight Γ P) (w z) hz hStrict'.le).symm⟩
  · intro d hd
    have he : {z | d < depth z} =ᵐ[μ] {z | b z * Real.exp d < (w z).im} := by
      filter_upwards [hPos] with z hz
      apply propext
      change d < Real.log (w z).im - Real.log (b z) ↔
        b z * Real.exp d < (w z).im
      have hLog := Real.log_mul hz.ne' (Real.exp_pos d).ne'
      rw [Real.log_exp] at hLog
      rw [lt_sub_iff_add_lt,add_comm d,←hLog]
      exact Real.log_lt_log_iff (mul_pos hz (Real.exp_pos _)) (w z).im_pos
    exact (measure_congr he).trans (hThreshold d hd)

end WP.V5.Brownian.BC
