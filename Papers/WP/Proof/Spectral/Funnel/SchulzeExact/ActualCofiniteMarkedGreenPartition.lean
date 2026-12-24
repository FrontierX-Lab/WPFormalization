import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCuspRadialPlateaus

/-! At the pinched waist the marked cusp retains the exact signed area
observer of the positive funnel, using its original unit width. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped BigOperators ContDiff MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps

private theorem reciprocal_upperLift_on_open
    (Γ : Subgroup SL(2, ℝ)) (O : Set (OrbitSurface Γ)) (r : OrbitSurface Γ → ℝ)
    (hPos : ∀ q ∈ O, 0 < r q)
    (h : ContDiffOn ℝ ∞ (actualRadialUpperLift Γ r) (actualRadialUpstairsChart Γ O)) :
    ContDiffOn ℝ ∞ (actualRadialUpperLift Γ (fun q => -1 / r q))
      (actualRadialUpstairsChart Γ O) := by
  have hLift {f : OrbitSurface Γ → ℝ} (x : ℍ) :
      actualRadialUpperLift Γ f (x : ℂ) = f (OrbitSurface.projection Γ x) := by
    rw [actualRadialUpperLift,dite_eq_left (show 0 < (x : ℂ).im from x.im_pos)]
  have hDiv := (contDiffOn_const (c := (-1 : ℝ))).div h (by
    rintro _ ⟨x,hx,rfl⟩
    rw [hLift]
    exact (hPos _ hx).ne')
  apply hDiv.congr
  rintro _ ⟨x,_,rfl⟩
  rw [hLift,Pi.div_apply,hLift]

/-- The marked cofinite cusp has the exact same soft signed-area observer
as the adjacent positive waist. Every other cusp retains its own height. -/
theorem exists_actual_cofinite_marked_green_partition
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [Fintype (ParabolicCuspClass Γ)] (hArea : OrbitSurface.area Γ univ ≠ ⊤)
    (c₀ : ParabolicCuspClass Γ) (e m : ℝ) (he : 0 < e) (hem : e < m) (hmQ : m < 1 / 4) :
    let T := OrbitSurface Γ
    let O := cuspClassRegionAt Γ (1 / 4)
    ∃ (θ : T → ℝ) (χ : ParabolicCuspClass Γ → T → ℝ),
      Continuous θ ∧ HasCompactSupport θ ∧
      ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (θ q : ℂ)))
        UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ c, Continuous (χ c) ∧ tsupport (χ c) ⊆ O c ∧
        ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (χ c q : ℂ)))
          UpperHalfPlane.upperHalfPlaneSet) ∧
      (∀ x ∈ displacementRegion (cuspClassPrimitive Γ c₀).val (1 / 4),
        χ c₀ (OrbitSurface.projection Γ x) = physicalEndExteriorCutoff (-(1 / 32)) (-(1 / 64))
          (-1 / ((classUnitFrame Γ c₀)⁻¹ • x).im)) ∧
      (∀ c ≠ c₀, ∀ x ∈ displacementRegion (cuspClassPrimitive Γ c).val (1 / 4),
        χ c (OrbitSurface.projection Γ x) = physicalEndExteriorCutoff
          (uniformHeight m) (uniformHeight e) ((classUnitFrame Γ c)⁻¹ • x).im) ∧
      (∀ c ≠ c₀, ∀ q ∈ cuspClassRegionAt Γ e c, χ c q = 1) ∧
      (∀ q ∈ cuspClassRegionAt Γ (Real.arsinh (1 / 128)) c₀, χ c₀ q = 1) ∧
      ∀ q, θ q ^ 2 + ∑ c, χ c q ^ 2 = 1 := by
  dsimp only
  classical
  let e₀ := Real.arsinh (1 / 128)
  let m₀ := Real.arsinh (1 / 64)
  have he₀ : 0 < e₀ := by
    change 0 < Real.arsinh (1 / 128)
    exact Real.arsinh_pos_iff.mpr (by norm_num)
  have hem₀ : e₀ < m₀ := Real.arsinh_strictMono (by norm_num)
  have hm₀Q : m₀ < 1 / 4 := Real.sinh_lt_sinh.mp (by
    dsimp only [m₀]
    rw [Real.sinh_arsinh]
    linarith [Real.self_le_sinh_iff.mpr (by norm_num : 0 ≤ (1 / 4 : ℝ))])
  have heHeight : uniformHeight e₀ = 64 := by
    norm_num [uniformHeight,e₀,Real.sinh_arsinh]
  have hmHeight : uniformHeight m₀ = 32 := by
    norm_num [uniformHeight,m₀,Real.sinh_arsinh]
  let ec (c : ParabolicCuspClass Γ) := if c = c₀ then e₀ else e
  let mc (c : ParabolicCuspClass Γ) := if c = c₀ then m₀ else m
  let O := cuspClassRegionAt Γ (1 / 4)
  let K (c : ParabolicCuspClass Γ) :=
    closedDisplacementImage Γ (cuspClassPrimitive Γ c).val (2 * mc c)
  let D (c : ParabolicCuspClass Γ) := cuspClassRegionAt Γ (ec c) c
  let A (c : ParabolicCuspClass Γ) := if c = c₀ then -(1 / 32) else uniformHeight m
  let B (c : ParabolicCuspClass Γ) := if c = c₀ then -(1 / 64) else uniformHeight e
  have hData (c : ParabolicCuspClass Γ) := exists_actual_unit_cusp_radial_plateaus Γ c
    (1 / 4) (mc c) (ec c) (by by_cases h : c = c₀ <;> simp [ec,h,he,he₀])
    (by by_cases h : c = c₀ <;> simp [ec,mc,h,hem,hem₀])
    (by
      by_cases h : c = c₀
      · simpa only [mc,ite_eq_left h] using hm₀Q
      · simpa only [mc,ite_eq_right h] using hmQ) le_rfl
  choose height hO hK hKO hDO hAB hHeight hA hB hRead using hData
  let r (c : ParabolicCuspClass Γ) (q : OrbitSurface Γ) :=
    if c = c₀ then -1 / height c q else height c q
  have hPositive (c : ParabolicCuspClass Γ) (q : OrbitSurface Γ) (hq : q ∈ O c) :
      0 < height c q := by
    change q ∈ cuspClassRegionAt Γ (1 / 4) c at hq
    rw [cuspClassRegionAt_representative] at hq
    obtain ⟨x,hx,rfl⟩ := hq
    rw [hRead c x hx]
    exact ((classUnitFrame Γ c)⁻¹ • x).im_pos
  have hr (c : ParabolicCuspClass Γ) :
      ContDiffOn ℝ ∞ (actualRadialUpperLift Γ (r c)) (actualRadialUpstairsChart Γ (O c)) := by
    by_cases hc : c = c₀
    · simpa only [r,ite_eq_left hc] using
        reciprocal_upperLift_on_open Γ (O c) (height c) (hPositive c) (hHeight c)
    · simpa only [r,ite_eq_right hc] using hHeight c
  have hrA (c : ParabolicCuspClass Γ) (q : OrbitSurface Γ) (hq : q ∈ O c) (hKn : q ∉ K c) :
      r c q ≤ A c := by
    have h := hA c q hq hKn
    by_cases hc : c = c₀
    · have hH : uniformHeight (mc c) = 32 := by simp only [mc,ite_eq_left hc,hmHeight]
      rw [hH] at h
      simp only [r,A,ite_eq_left hc,neg_div,neg_le_neg_iff]
      exact one_div_le_one_div_of_le (hPositive c q hq) h
    · simpa only [A,r,mc,ite_eq_right hc] using h
  have hrB (c : ParabolicCuspClass Γ) (q : OrbitSurface Γ) (hq : q ∈ D c) : B c ≤ r c q := by
    have h := hB c q hq
    by_cases hc : c = c₀
    · have hH : uniformHeight (ec c) = 64 := by simp only [ec,ite_eq_left hc,heHeight]
      rw [hH] at h
      simp only [r,B,ite_eq_left hc,neg_div,neg_le_neg_iff]
      exact one_div_le_one_div_of_le (by norm_num) h
    · simpa only [B,r,ec,ite_eq_right hc] using h
  have hStrict (c : ParabolicCuspClass Γ) : A c < B c := by
    by_cases hc : c = c₀
    · norm_num [A,B,hc]
    · simpa only [A,B,mc,ec,ite_eq_right hc] using hAB c
  have hCompact : IsCompact (⋃ c ∈ (Finset.univ : Finset (ParabolicCuspClass Γ)), D c)ᶜ := by
    apply (isCompact_deepParabolicTruncation Γ hArea (min e₀ e) (lt_min he₀ he)).of_isClosed_subset
      (isOpen_iUnion fun c =>
        isOpen_iUnion fun _ => isOpen_cuspClassRegionAt Γ (ec c) c).isClosed_compl
    intro q hq
    change q ∉ parabolicThinPart Γ (min e₀ e)
    rw [parabolicThinPart_eq_cuspClassRegions]
    intro hThin
    obtain ⟨c,hc⟩ := mem_iUnion.mp hThin
    apply hq
    refine mem_iUnion₂.mpr ⟨c,Finset.mem_univ _,?_⟩
    rw [cuspClassRegionAt_representative] at hc
    obtain ⟨x,hx,rfl⟩ := hc
    rw [cuspClassRegionAt_representative]
    have hec : min e₀ e ≤ ec c := by
      by_cases hc₀ : c = c₀
      · simpa only [ec,ite_eq_left hc₀] using (min_le_left e₀ e)
      · simpa only [ec,ite_eq_right hc₀] using (min_le_right e₀ e)
    have hMove : dist x (((cuspClassPrimitive Γ c).val : SL(2, ℝ)) • x) < 2 * min e₀ e := hx
    exact ⟨x,hMove.trans_le (by linarith),rfl⟩
  obtain ⟨θ,χ,hθ,hθK,hθDiff,hχ,hSq⟩ := exists_actual_squared_end_partition Γ Finset.univ
    O K D r A B (fun c _ => hO c) (fun c _ => hK c) (fun c _ => hKO c) (fun c _ => hDO c)
    (fun _ _ _ _ h => cuspClassQuarterRegions_pairwiseDisjoint Γ h)
    (fun c _ => hrA c) (fun c _ => hrB c) (fun c _ => hStrict c) (fun c _ => hr c) hCompact
  refine ⟨θ,χ,hθ,hθK,hθDiff,?_,?_,?_,?_,?_,hSq⟩
  · intro c
    exact ⟨(hχ c (Finset.mem_univ _)).1,(hχ c (Finset.mem_univ _)).2.1,
      (hχ c (Finset.mem_univ _)).2.2.1⟩
  · intro x hx
    have hOq : OrbitSurface.projection Γ x ∈ O c₀ := by
      change OrbitSurface.projection Γ x ∈ cuspClassRegionAt Γ (1 / 4) c₀
      rw [cuspClassRegionAt_representative]
      exact ⟨x,hx,rfl⟩
    simpa only [A,B,r,ite_eq_left rfl,hRead c₀ x hx] using
      (hχ c₀ (Finset.mem_univ _)).2.2.2.1 (OrbitSurface.projection Γ x) hOq
  · intro c hc x hx
    have hOq : OrbitSurface.projection Γ x ∈ O c := by
      change OrbitSurface.projection Γ x ∈ cuspClassRegionAt Γ (1 / 4) c
      rw [cuspClassRegionAt_representative]
      exact ⟨x,hx,rfl⟩
    simpa only [A,B,r,ite_eq_right hc,hRead c x hx] using
      (hχ c (Finset.mem_univ _)).2.2.2.1 (OrbitSurface.projection Γ x) hOq
  · intro c hc q hq
    apply (hχ c (Finset.mem_univ _)).2.2.2.2 q
    simpa only [D,ec,ite_eq_right hc] using hq
  · intro q hq
    apply (hχ c₀ (Finset.mem_univ _)).2.2.2.2 q
    simpa only [D,ec,ite_eq_left rfl,e₀,ite_true] using hq

end WP.V5.Spectral.SchulzeExact
