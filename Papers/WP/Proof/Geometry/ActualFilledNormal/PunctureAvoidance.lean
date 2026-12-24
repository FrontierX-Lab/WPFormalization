import Papers.WP.Proof.Geometry.ActualFilledNormal.PuncturedCapPath

/-! Small stock chart detours remove one or all added cusp points from a
true filled C1 competitor without increasing its length by a fixed amount. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory Metric Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology Interval

namespace WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.FilledCapWeight WP.V5.Spectral.PlanarCutoffs
open WP.V5.Spectral.CuspDisk
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.MetricConstruction

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "A" => groupActualAtlas Γ
local notation "W" => groupActualWeight Γ

private def sliceParameter (a b t : ℝ) : ℝ := a + (b-a)*t

private theorem sliceParameter_c1 (a b : ℝ) : ContDiff ℝ 1 (sliceParameter a b) := by
  unfold sliceParameter
  fun_prop

private theorem sliceParameter_maps (a b : ℝ) (hab : a ≤ b) :
    MapsTo (sliceParameter a b) (Icc 0 1) (Icc a b) := by
  intro t ht
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab) ht.1)
  · have h := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hab)
    unfold sliceParameter
    linarith

private theorem group_slice_curveLength (γ : ℝ → FilledPoint Γ) (hγ : IsC1Curve A γ)
    (a b : ℝ) (hab : a ≤ b) :
    curveLength W (γ ∘ sliceParameter a b) =
      ENNReal.ofReal (∫ t in a..b, curveSpeed W γ t) := by
  have hSmooth := sliceParameter_c1 a b
  have hMon : Monotone (sliceParameter a b) := by
    intro s t h
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab))
  rw [group_curveLength_eq_integral Γ _ (group_curve_comp_parameter Γ hγ hSmooth),
    group_integral_speed_comp_monotone Γ hγ hSmooth hMon]
  simp [sliceParameter]

private theorem group_slice_prefix_suffix_length_le (γ : ℝ → FilledPoint Γ) (hγ : IsC1Curve A γ)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    curveLength W (γ ∘ sliceParameter 0 a) + curveLength W (γ ∘ sliceParameter b 1) ≤ curveLength W γ := by
  rw [group_slice_curveLength Γ γ hγ 0 a ha,group_slice_curveLength Γ γ hγ b 1 hb,
    group_curveLength_eq_integral Γ γ hγ,
    ← ENNReal.ofReal_add
      (intervalIntegral.integral_nonneg_of_forall ha (group_curveSpeed_nonneg Γ γ))
      (intervalIntegral.integral_nonneg_of_forall hb (group_curveSpeed_nonneg Γ γ))]
  apply ENNReal.ofReal_le_ofReal
  have hC := group_curveSpeed_continuous Γ γ hγ
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hC.intervalIntegrable 0 a) (hC.intervalIntegrable a b)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hC.intervalIntegrable 0 b) (hC.intervalIntegrable b 1)
  linarith [intervalIntegral.integral_nonneg_of_forall (μ := volume) hab (group_curveSpeed_nonneg Γ γ)]

private theorem exists_first_last_cap_intersections (γ : ℝ → FilledPoint Γ) (hγ : Continuous γ)
    (D U : Set (FilledPoint Γ)) (hClosed : IsClosed D) (hOpen : IsOpen U) (hUD : U ⊆ D)
    (h0 : γ 0 ∉ D) (h1 : γ 1 ∉ D) (hMeet : ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ D) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < 1 ∧
      γ a ∈ D \ U ∧ γ b ∈ D \ U ∧
      (∀ t ∈ Ico 0 a, γ t ∉ D) ∧ (∀ t ∈ Ioc b 1, γ t ∉ D) := by
  let T := Icc (0 : ℝ) 1 ∩ γ ⁻¹' D
  have hT : IsCompact T := isCompact_Icc.inter_right (hClosed.preimage hγ)
  have hNE : T.Nonempty := by
    obtain ⟨t,ht,hD⟩ := hMeet
    exact ⟨t,ht,hD⟩
  obtain ⟨a,ha,hMin⟩ := hT.exists_isMinOn hNE continuous_id.continuousOn
  obtain ⟨b,hb,hMax⟩ := hT.exists_isMaxOn hNE continuous_id.continuousOn
  have ha₀ : 0 < a := lt_of_le_of_ne ha.1.1 (fun h => h0 (h.symm ▸ ha.2))
  have hb₁ : b < 1 := lt_of_le_of_ne hb.1.2 (fun h => h1 (h ▸ hb.2))
  have hab : a ≤ b := hMin hb
  have hPre (t : ℝ) (ht : t ∈ Ico 0 a) : γ t ∉ D := by
    intro hD
    exact (not_le_of_gt ht.2) (hMin ⟨⟨ht.1,ht.2.le.trans ha.1.2⟩,hD⟩)
  have hPost (t : ℝ) (ht : t ∈ Ioc b 1) : γ t ∉ D := by
    intro hD
    exact (not_le_of_gt ht.1) (hMax ⟨⟨hb.1.1.trans ht.1.le,ht.2⟩,hD⟩)
  have hK : IsClosed (γ ⁻¹' Uᶜ) := hOpen.isClosed_compl.preimage hγ
  have haU : γ a ∉ U := closure_minimal (show Ico (0 : ℝ) a ⊆ γ ⁻¹' Uᶜ from
    fun t ht h => hPre t ht (hUD h)) hK
    (by rw [closure_Ico ha₀.ne]; exact ⟨ha₀.le,le_rfl⟩)
  have hbU : γ b ∉ U := closure_minimal (show Ioc b (1 : ℝ) ⊆ γ ⁻¹' Uᶜ from
    fun t ht h => hPost t ht (hUD h)) hK
    (by rw [closure_Ioc hb₁.ne]; exact ⟨le_rfl,hb₁.le⟩)
  exact ⟨a,b,ha₀,hab,hb₁,⟨ha.2,haU⟩,⟨hb.2,hbU⟩,hPre,hPost⟩

/-- Remove one actual filled cusp point from a competitor. Newly visited
points are old points, so previously avoided cusps stay avoided. -/
theorem exists_group_curve_avoiding_one_center (γ : ℝ → FilledPoint Γ) (hγ : IsC1Curve A γ)
    (hOld0 : γ 0 ∈ range (oldPoint Γ)) (hOld1 : γ 1 ∈ range (oldPoint Γ))
    (c : ParabolicCuspClass Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ → FilledPoint Γ, IsC1Curve A β ∧ β 0 = γ 0 ∧ β 1 = γ 1 ∧
      β '' Icc 0 1 ⊆ (γ '' Icc 0 1 \ {newPoint Γ c}) ∪ range (oldPoint Γ) ∧
      curveLength W β ≤ curveLength W γ + ENNReal.ofReal ε := by
  classical
  by_cases hMeet : newPoint Γ c ∈ γ '' Icc 0 1
  swap
  · refine ⟨γ,hγ,rfl,rfl,fun x hx => Or.inl ⟨hx,?_⟩,le_add_right le_rfl⟩
    exact fun hn => hMeet (mem_singleton_iff.mp hn ▸ hx)
  obtain ⟨K,hK,hDetour⟩ := exists_group_punctured_cap_detour Γ
  let e := centerFilledChart Γ c
  have hZeroT : (0 : ℂ) ∈ e.target := by
    rw [show e.target = _ from centerFilledChart_target Γ c]
    simpa only [mem_ofPred_eq,norm_zero] using cuspDiskRadius_pos fillCut
  have hZero : e.symm 0 = newPoint Γ c := by
    rw [show e.symm 0 = centerChart Γ c ⟨0,by simpa only [norm_zero] using cuspDiskRadius_pos fillCut⟩
      from centerFilledChart_symm_apply Γ c 0 (by simpa only [norm_zero] using cuspDiskRadius_pos fillCut)]
    simp [centerChart]
  have hStartNe : e.symm 0 ≠ γ 0 := by
    obtain ⟨x,hx⟩ := hOld0
    rw [hZero,←hx]
    exact Sum.inr_ne_inl
  have hEndNe : e.symm 0 ≠ γ 1 := by
    obtain ⟨x,hx⟩ := hOld1
    rw [hZero,←hx]
    exact Sum.inr_ne_inl
  have hCont : ContinuousAt e.symm (0 : ℂ) := e.continuousOn_symm.continuousAt
    (e.open_target.mem_nhds hZeroT)
  have hNear₀ : ∀ᶠ z : ℂ in 𝓝 0, e.symm z ≠ γ 0 :=
    hCont.eventually (isClosed_singleton.isOpen_compl.mem_nhds hStartNe)
  have hNear₁ : ∀ᶠ z : ℂ in 𝓝 0, e.symm z ≠ γ 1 :=
    hCont.eventually (isClosed_singleton.isOpen_compl.mem_nhds hEndNe)
  obtain ⟨δ,hδ,hNear⟩ := Metric.mem_nhds_iff.mp (hNear₀.and hNear₁)
  let ρ := min (δ/2) (min (fillRadius/2) (ε/(2*K)))
  have hFill : 0 < fillRadius := cuspDiskRadius_pos fillCut
  have hρ : 0 < ρ := lt_min (half_pos hδ) (lt_min (half_pos hFill) (div_pos hε (by positivity)))
  have hρD : ρ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hρF : ρ < fillRadius := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hFill)
  have hρε : K*ρ ≤ ε := by
    have h := (min_le_right (δ/2) _).trans (min_le_right (fillRadius/2) (ε/(2*K)))
    have hB := (le_div_iff₀ (show 0 < 2*K by positivity)).mp h
    nlinarith
  let D := e.symm '' closedBall (0 : ℂ) ρ
  let U := e.symm '' ball (0 : ℂ) ρ
  have hTarget : closedBall (0 : ℂ) ρ ⊆ e.target := by
    intro z hz
    rw [show e.target = _ from centerFilledChart_target Γ c]
    exact (by simpa only [mem_closedBall,dist_zero_right] using hz : ‖z‖ ≤ ρ).trans_lt hρF
  have hD : IsClosed D := ((isCompact_closedBall (0:ℂ) ρ).image_of_continuousOn
    (e.continuousOn_symm.mono hTarget)).isClosed
  have hU : IsOpen U := e.isOpen_image_symm_of_subset_target isOpen_ball
    (ball_subset_closedBall.trans hTarget)
  have hUD : U ⊆ D := image_mono ball_subset_closedBall
  have hBound (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) ρ) : e.symm z ≠ γ 0 ∧ e.symm z ≠ γ 1 :=
    hNear (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hρD))
  have h0 : γ 0 ∉ D := fun ⟨z,hz,he⟩ => (hBound z hz).1 he
  have h1 : γ 1 ∉ D := fun ⟨z,hz,he⟩ => (hBound z hz).2 he
  have hCenterD : newPoint Γ c ∈ D := ⟨0,mem_closedBall_self hρ.le,hZero⟩
  obtain ⟨t,ht,htc⟩ := hMeet
  obtain ⟨a,b,ha,hab,hb,haD,hbD,hPre,hPost⟩ :=
    exists_first_last_cap_intersections Γ γ hγ.1 D U hD hU hUD h0 h1 ⟨t,ht,htc.symm ▸ hCenterD⟩
  have hBoundary (v : FilledPoint Γ) (hv : v ∈ D \ U) : ∃ x : ℂ, ‖x‖ = ρ ∧ e.symm x = v := by
    obtain ⟨x,hx,he⟩ := hv.1
    have hle : ‖x‖ ≤ ρ := by simpa only [mem_closedBall,dist_zero_right] using hx
    have hge : ρ ≤ ‖x‖ := le_of_not_gt fun h => hv.2
      ⟨x,by simpa only [mem_ball,dist_zero_right] using h,he⟩
    exact ⟨x,le_antisymm hle hge,he⟩
  obtain ⟨x,hx,hxv⟩ := hBoundary (γ a) haD
  obtain ⟨y,hy,hyv⟩ := hBoundary (γ b) hbD
  obtain ⟨η,hη,hη0,hη1,hηR,hηL⟩ := hDetour c ρ hρ hρF x y hx hy
  let α := γ ∘ sliceParameter 0 a
  let ζ := γ ∘ sliceParameter b 1
  have hα := group_curve_comp_parameter Γ hγ (sliceParameter_c1 0 a)
  have hζ := group_curve_comp_parameter Γ hγ (sliceParameter_c1 b 1)
  have hα0 : α 0 = γ 0 := by simp [α,sliceParameter]
  have hα1 : α 1 = γ a := by simp [α,sliceParameter]
  have hζ0 : ζ 0 = γ b := by simp [ζ,sliceParameter]
  have hζ1 : ζ 1 = γ 1 := by simp [ζ,sliceParameter]
  obtain ⟨ι,hι,hι0,hι1,hιR,hιL⟩ :=
    group_exists_curve_join Γ α η hα hη (hα1.trans ((hη0.trans hxv).symm))
  obtain ⟨β,hβ,hβ0,hβ1,hβR,hβL⟩ :=
    group_exists_curve_join Γ ι ζ hι hζ (hι1.trans ((hη1.trans hyv).trans hζ0.symm))
  refine ⟨β,hβ,hβ0.trans (hι0.trans hα0),hβ1.trans hζ1,?_ ,?_⟩
  · have hEndpoint (u : ℂ) (hu : ‖u‖ = ρ) : e.symm u ≠ newPoint Γ c := by
      intro he
      have hMem : u ∈ e.target :=
        hTarget (mem_closedBall.mpr (by rw [dist_zero_right,hu]))
      have hEq := e.symm.injOn hMem hZeroT (he.trans hZero.symm)
      rw [hEq,norm_zero] at hu
      exact hρ.ne hu
    have hαR : α '' Icc 0 1 ⊆ γ '' Icc 0 1 \ {newPoint Γ c} := by
      rintro _ ⟨s,hs,rfl⟩
      let v := sliceParameter 0 a s
      have hv := sliceParameter_maps 0 a ha.le hs
      refine ⟨⟨v,Icc_subset_Icc le_rfl (hab.trans hb.le) hv,rfl⟩,?_⟩
      intro he
      change γ v = newPoint Γ c at he
      rcases lt_or_eq_of_le hv.2 with hlt | heq
      · exact hPre v ⟨hv.1,hlt⟩ (he.symm ▸ hCenterD)
      · exact hEndpoint x hx (hxv.trans (heq ▸ he))
    have hζR : ζ '' Icc 0 1 ⊆ γ '' Icc 0 1 \ {newPoint Γ c} := by
      rintro _ ⟨s,hs,rfl⟩
      let v := sliceParameter b 1 s
      have hv := sliceParameter_maps b 1 hb.le hs
      refine ⟨⟨v,Icc_subset_Icc (ha.le.trans hab) le_rfl hv,rfl⟩,?_⟩
      intro he
      change γ v = newPoint Γ c at he
      rcases lt_or_eq_of_le hv.1 with hlt | heq
      · exact hPost v ⟨hlt,hv.2⟩ (he.symm ▸ hCenterD)
      · exact hEndpoint y hy (hyv.trans (heq.symm ▸ he))
    intro p hp
    rcases hβR (image_subset_range β _ hp) with hi | hz
    · rcases hιR (image_subset_range ι _ hi) with haP | hηP
      · exact Or.inl (hαR haP)
      · exact Or.inr (hηR (image_subset_range η _ hηP))
    · exact Or.inl (hζR hz)
  · rw [hβL,hιL]
    have hs := group_slice_prefix_suffix_length_le Γ γ hγ a b ha.le hab hb.le
    calc
      curveLength W α + curveLength W η + curveLength W ζ =
          (curveLength W α + curveLength W ζ) + curveLength W η := by ac_rfl
      _ ≤ curveLength W γ + ENNReal.ofReal ε :=
        add_le_add hs (hηL.trans (ENNReal.ofReal_le_ofReal hρε))

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem newPoint_notMem_oldRange (c : ParabolicCuspClass Γ) :
    newPoint Γ c ∉ range (oldPoint Γ) := by
  rintro ⟨_,h⟩
  exact Sum.inl_ne_inr h

private theorem exists_group_curve_avoiding_finset (γ : ℝ → FilledPoint Γ) (hγ : IsC1Curve A γ)
    (hOld0 : γ 0 ∈ range (oldPoint Γ)) (hOld1 : γ 1 ∈ range (oldPoint Γ))
    (S : Finset (ParabolicCuspClass Γ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ → FilledPoint Γ, IsC1Curve A β ∧ β 0 = γ 0 ∧ β 1 = γ 1 ∧
      β '' Icc 0 1 ⊆ (γ '' Icc 0 1) ∪ range (oldPoint Γ) ∧
      (∀ c ∈ S, newPoint Γ c ∉ β '' Icc 0 1) ∧
      curveLength W β ≤ curveLength W γ + ENNReal.ofReal ε := by
  classical
  induction S using Finset.induction generalizing ε with
  | empty =>
    exact ⟨γ,hγ,rfl,rfl,subset_union_left,by simp,le_add_right le_rfl⟩
  | @insert c S hc ih =>
    obtain ⟨η,hη,hη0,hη1,hηR,hηS,hηL⟩ := ih (half_pos hε)
    obtain ⟨β,hβ,hβ0,hβ1,hβR,hβL⟩ := exists_group_curve_avoiding_one_center Γ η hη
      (hη0.symm ▸ hOld0) (hη1.symm ▸ hOld1) c (half_pos hε)
    refine ⟨β,hβ,hβ0.trans hη0,hβ1.trans hη1,?_ ,?_ ,?_⟩
    · intro x hx
      exact (hβR hx).elim (fun h => hηR h.1) Or.inr
    · intro d hd hβD
      rcases hβR hβD with ⟨hηD,hne⟩ | hOld
      · rcases Finset.mem_insert.mp hd with h | h
        · subst d
          exact hne (mem_singleton _)
        · exact hηS d h hηD
      · exact newPoint_notMem_oldRange Γ d hOld
    · have h := hβL.trans (add_le_add hηL (le_refl (ENNReal.ofReal (ε/2))))
      rw [add_assoc,← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,add_halves] at h
      exact h

/-- Old points can be joined arbitrarily close to the true filled length by
genuine C¹ competitors wholly avoiding the added cusp points on the path. -/
theorem exists_group_old_curve_near_filled_length (γ : ℝ → FilledPoint Γ) (hγ : IsC1Curve A γ)
    (hOld0 : γ 0 ∈ range (oldPoint Γ)) (hOld1 : γ 1 ∈ range (oldPoint Γ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ → FilledPoint Γ, IsC1Curve A β ∧ β 0 = γ 0 ∧ β 1 = γ 1 ∧
      β '' Icc 0 1 ⊆ range (oldPoint Γ) ∧
      curveLength W β ≤ curveLength W γ + ENNReal.ofReal ε := by
  classical
  let T := γ '' Icc (0 : ℝ) 1
  have hT : IsCompact T := isCompact_Icc.image hγ.1
  have hFinite := LocallyFinite.finite_nonempty_inter_compact
    (locallyFinite_bufferedClosedCaps Γ normInnerCut_pos normInnerCut_lt_fillCut) hT
  have hAll (c : ParabolicCuspClass Γ) (hc : newPoint Γ c ∈ T) : c ∈ hFinite.toFinset := by
    apply hFinite.mem_toFinset.mpr
    refine ⟨newPoint Γ c,?_ ,hc⟩
    rw [groupClosedCap_eq_range]
    refine ⟨⟨0,by simpa only [norm_zero] using capRadius_positive.le⟩,?_⟩
    change centerChart Γ c ⟨0,(norm_zero (E := ℂ)).trans_lt (cuspDiskRadius_pos fillCut)⟩ = newPoint Γ c
    simp [centerChart]
  obtain ⟨β,hβ,hβ0,hβ1,hβR,hAvoid,hβL⟩ :=
    exists_group_curve_avoiding_finset Γ γ hγ hOld0 hOld1 hFinite.toFinset hε
  refine ⟨β,hβ,hβ0,hβ1,?_ ,hβL⟩
  intro x hx
  cases x with
  | inl q => exact ⟨q,rfl⟩
  | inr c =>
    exfalso
    rcases hβR hx with hγC | hOld
    · exact hAvoid c (hAll c hγC) hx
    · exact newPoint_notMem_oldRange Γ c hOld

end WP.V5.Spectral.ActualFilledNormal
