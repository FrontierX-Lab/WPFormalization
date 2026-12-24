import Papers.WP.Proof.Geometry.ActualFilledNormal.OldWindowCuspClasses
import Papers.WP.Proof.Geometry.ActualModifiedArea.RootDomination
import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.ClassHeight

/-! The exact original depth test on an old root, before filling and without
a finite cusp enumeration. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.UniformCusps WP.V5.Spectral.SourceCuspFilling
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.CuspRelative

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The core removes precisely the old physical cusp tails beyond depth
`τ`. The original horocycle at that depth remains in the core. -/
def groupRootDepthCore (τ : ℝ) : Set (OrbitSurface Γ) :=
  (⋃ c : ParabolicCuspClass Γ, cuspClassRegionAt Γ (rootDepthParameter τ) c)ᶜ

theorem groupRootDepthCore_closed (τ : ℝ) : IsClosed (groupRootDepthCore Γ τ) :=
  (isOpen_iUnion (isOpen_cuspClassRegionAt Γ (rootDepthParameter τ))).isClosed_compl

/-- On the actual old universal cover the strict excluded event is exactly
the primitive short-parabolic displacement test at the given root. -/
theorem old_root_not_in_groupDepthCore_iff (o : ℍ) (τ : ℝ) :
    OrbitSurface.projection Γ o ∉ groupRootDepthCore Γ τ ↔
      ∃ a : primitiveParabolics Γ, dist o (a.val • o) < 2 * rootDepthParameter τ := by
  let e := rootDepthParameter τ
  have he : 0 < e := root_depth_parameter_pos τ
  change ¬ (OrbitSurface.projection Γ o ∉ ⋃ c : ParabolicCuspClass Γ, cuspClassRegionAt Γ e c) ↔ _
  rw [not_not]
  constructor
  · intro h
    obtain ⟨c,hc⟩ := mem_iUnion.mp h
    rw [cuspClassRegionAt_representative] at hc
    obtain ⟨z,hz,hProj⟩ := hc
    change dist z ((cuspClassPrimitive Γ c).val • z) < 2 * e at hz
    obtain ⟨d,hLeft,hRight⟩ := exists_between (show
      dist z ((cuspClassPrimitive Γ c).val • z) / 2 < e by linarith)
    have hd : 0 < d := lt_of_le_of_lt (by positivity) hLeft
    have hClosed : OrbitSurface.projection Γ o ∈ closure (cuspClassRegionAt Γ d c) := by
      rw [cuspClassRegionAt_representative]
      exact subset_closure ⟨z,by
        change dist z ((cuspClassPrimitive Γ c).val • z) < 2 * d
        linarith,hProj⟩
    obtain ⟨a,_,hA⟩ := (old_point_mem_closed_cuspClass_iff Γ c o d hd).mp hClosed
    exact ⟨a,hA.trans_lt (by linarith)⟩
  · rintro ⟨a,ha⟩
    exact mem_iUnion.mpr ⟨Quotient.mk (parabolicCuspSetoid Γ) a,o,ha,rfl⟩

/-- For an original finitely labelled input this is the already used exact
root cutoff, with no change of threshold or omitted labels. -/
theorem groupRootDepthCore_eq_finite {G : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry G n) (τ : ℝ) :
    letI := C.discrete
    letI := C.free
    groupRootDepthCore C.lift.group τ = rootDepthCore C τ := by
  let := C.discrete
  let := C.free
  unfold groupRootDepthCore rootDepthCore uniformCore
  congr 1
  ext q
  simp only [mem_iUnion,uniform_tail_range]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨j,rfl⟩ := (sourceCuspEquiv C).surjective c
    exact ⟨j,by rwa [← sourceCuspEquiv_region C j]⟩
  · rintro ⟨j,hj⟩
    exact ⟨sourceCuspEquiv C j,by rwa [sourceCuspEquiv_region C j]⟩

/-- Increasing the old depth cutoff retains more of the original surface. -/
theorem groupRootDepthCore_mono : Monotone (groupRootDepthCore Γ) := by
  intro σ τ hστ q hq hDeep
  obtain ⟨c,hc⟩ := mem_iUnion.mp hDeep
  have hDepth : rootDepthParameter τ ≤ rootDepthParameter σ := by
    unfold rootDepthParameter
    apply Real.arsinh_le_arsinh.mpr
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hστ))
      (Real.sinh_pos_iff.mpr normInnerCut_pos).le
  rw [cuspClassRegionAt_representative] at hc
  obtain ⟨z,hz,hProj⟩ := hc
  apply hq
  apply mem_iUnion.mpr
  refine ⟨c,?_⟩
  rw [cuspClassRegionAt_representative]
  refine ⟨z,?_ ,hProj⟩
  change dist z ((cuspClassPrimitive Γ c).val • z) < 2 * rootDepthParameter σ
  exact (show dist z ((cuspClassPrimitive Γ c).val • z) < 2 * rootDepthParameter τ from hz).trans_le
    (mul_le_mul_of_nonneg_left hDepth (by norm_num))

/-- Every actual old point has finite physical cusp depth, uniformly
with respect to the original choice of cusp representatives. -/
theorem exists_group_old_root_shallow (q : OrbitSurface Γ) :
    ∃ τ : ℝ, 0 ≤ τ ∧ q ∈ groupRootDepthCore Γ τ := by
  have hQuarter (τ : ℝ) (hτ : 0 ≤ τ) (d : ParabolicCuspClass Γ)
      (hd : q ∈ cuspClassRegionAt Γ (rootDepthParameter τ) d) :
      q ∈ cuspClassRegionAt Γ (1/4) d :=
    closure_cuspClassRegionAt_subset_quarter Γ _ (root_depth_parameter_pos τ)
      ((root_depth_parameter_le_inner τ hτ).trans_lt
        (normInnerCut_le_outer.trans_lt (by norm_num))) d (subset_closure hd)
  by_cases h : ∃ c : ParabolicCuspClass Γ, q ∈ cuspClassRegionAt Γ (1/4) c
  · obtain ⟨c,hc⟩ := h
    let Y := uniformHeight normInnerCut
    let L := groupCuspHeight Γ c q hc
    have hY : 0 < Y := uniform_height_pos _ normInnerCut_pos
    let τ := max 0 (Real.log L - Real.log Y)
    have hτ : 0 ≤ τ := le_max_left _ _
    refine ⟨τ,hτ,?_⟩
    intro hD
    obtain ⟨d,hd⟩ := mem_iUnion.mp hD
    have hdQ := hQuarter τ hτ d hd
    have hdc : d = c := by
      by_contra hne
      exact disjoint_left.mp (cuspClassQuarterRegions_pairwiseDisjoint Γ hne) hdQ hc
    subst d
    have hHeight := (groupCuspHeight_gt_iff Γ c hc (root_depth_parameter_pos τ)
      ((root_depth_parameter_le_inner τ hτ).trans (normInnerCut_le_outer.trans (by norm_num)))).mpr hd
    change uniformHeight (rootDepthParameter τ) < L at hHeight
    rw [root_depth_height] at hHeight
    have hLog := Real.log_lt_log (mul_pos hY (Real.exp_pos τ)) hHeight
    change Real.log (Y * Real.exp τ) < _ at hLog
    rw [Real.log_mul hY.ne' (Real.exp_pos τ).ne',Real.log_exp] at hLog
    linarith [le_max_right (0:ℝ) (Real.log L - Real.log Y)]
  · refine ⟨0,le_rfl,?_⟩
    intro hD
    obtain ⟨d,hd⟩ := mem_iUnion.mp hD
    exact h ⟨d,hQuarter 0 le_rfl d hd⟩

section RootTransport
variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

private theorem old_root_deep_transport {o p : ℍ} {r : ℝ} (hr : 0 < r) (τ : ℝ)
    (hLarge : rootDepthParameter τ ≤ r)
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r)
    (hF : F (ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le) =
      ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le)
    (hd : OrbitSurface.projection Γ o ∉ groupRootDepthCore Γ τ) :
    OrbitSurface.projection Δ p ∉ groupRootDepthCore Δ τ := by
  obtain ⟨a,ha⟩ := (old_root_not_in_groupDepthCore_iff Γ o τ).mp hd
  obtain ⟨e,heLow,heHigh⟩ := exists_between (show dist o (a.val • o)/2 < rootDepthParameter τ by linarith)
  have he : 0 < e := lt_of_le_of_lt (by positivity) heLow
  let c := Quotient.mk (parabolicCuspSetoid Γ) a
  have hTail := (old_point_mem_closed_cuspClass_iff Γ c o e he).mpr ⟨a,rfl,by linarith⟩
  obtain ⟨E,hE,_,hFwd,hBack⟩ :=
    pointed_ball_recognizes_short_decks_with_lift Γ Δ hr F hF
  have hBack' (b : Δ) (hb : dist (b • E o) (E o) < 2*r) :
      ∃ a : Γ, ∀ w : ℍ, E (a • w) = b • E w := hBack b (by simpa only [hE] using hb)
  have hBudget : 2*dist o o + 2*e < 2*r := by
    rw [dist_self]
    linarith [heHigh.trans_le hLarge]
  obtain ⟨_,b,_,_,_,hUse⟩ :=
    old_window_visible_cuspClass_transport Γ Δ E o (2*r) hFwd hBack' o e he hBudget c hTail
  rw [hE] at hUse
  obtain ⟨b',_,hb'⟩ := (old_point_mem_closed_cuspClass_iff Δ _ p e he).mp hUse
  exact (old_root_not_in_groupDepthCore_iff Δ p τ).mpr ⟨b',hb'.trans_lt (by linarith)⟩

/-- An exact old rooted ball containing the displacement cutoff determines
whether the original root lies in the retained shallow event. -/
theorem group_root_shallow_iff_of_old_ball {o p : ℍ} {r : ℝ} (hr : 0 < r) (τ : ℝ)
    (hLarge : rootDepthParameter τ ≤ r)
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r)
    (hF : F (ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le) =
      ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le) :
    OrbitSurface.projection Γ o ∈ groupRootDepthCore Γ τ ↔
      OrbitSurface.projection Δ p ∈ groupRootDepthCore Δ τ := by
  classical
  have hF' : F.symm (ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le) =
      ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le :=
    F.symm_apply_eq.mpr hF.symm
  have h := not_congr (Iff.intro (old_root_deep_transport Γ Δ hr τ hLarge F hF)
    (old_root_deep_transport Δ Γ hr τ hLarge F.symm hF'))
  simpa only [not_not] using h

end RootTransport

end WP.V5.Spectral.ActualFilledNormal
