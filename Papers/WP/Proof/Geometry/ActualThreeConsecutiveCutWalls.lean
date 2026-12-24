import Papers.WP.Proof.Geometry.ActualPeriodicAxisNestedShore

/-! A complete original transverse geodesic orders the true forward
half-planes of three successive disjoint cuff lifts. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

variable (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ]

/-- The actual strict shore ahead of a transverse geodesic is exactly
the open arclength interval following its unique contact. -/
theorem original_open_shore_of_transverse_axis_iff_parameter
    (c : Classes.Primitive Δ) (g : Δ) (a : ℝ → ℍ) (ha : Isometry a)
    (s r : ℝ) (hsr : s < r) (hs : a s ∈ axisLift Δ c g) (hr : a r ∉ axisLift Δ c g)
    (t : ℝ) :
    a t ∈ originalOpenCutSide Δ c g (cutLiftSide Δ (a r) c g) ↔ s < t := by
  let h (t : ℝ) := boundaryAxisAffine (liftFrame Δ c g) (klein (a t))
  have hZero (t : ℝ) : h t = 0 ↔ a t ∈ axisLift Δ c g := by
    rw [axisLift_eq_normalized]
    exact boundaryAxisAffine_zero_iff _ _
  have hS := (hZero s).mpr hs
  have hR := (hZero r).not.mpr hr
  obtain hm | hm := original_klein_wall_height_strict_mono_or_anti a ha
    (boundaryAxisAffine (liftFrame Δ c g)) s r hS hR
  · have hrR : 0 < h r := hS ▸ hm hsr
    change ((a t ∉ axisLift Δ c g) ∧ decide (h t < 0) = decide (h r < 0)) ↔ _
    rw [← hZero,decide_eq_false hrR.not_gt,decide_eq_false_iff_not]
    constructor
    · rintro ⟨hne,hle⟩
      by_contra! hts
      have hh : h t ≤ h s := hm.monotone hts
      exact hne (le_antisymm (hS ▸ hh) (le_of_not_gt hle))
    · intro ht
      have hh : 0 < h t := hS ▸ hm ht
      exact ⟨hh.ne',hh.not_gt⟩
  · have hrR : h r < 0 := hS ▸ hm hsr
    change ((a t ∉ axisLift Δ c g) ∧ decide (h t < 0) = decide (h r < 0)) ↔ _
    rw [← hZero,decide_eq_true hrR,decide_eq_true_iff]
    constructor
    · rintro ⟨_,hlt⟩
      by_contra! hts
      have hh : h s ≤ h t := hm.antitone hts
      exact hlt.not_ge (hS ▸ hh)
    · intro ht
      have hh : h t < 0 := hS ▸ hm ht
      exact ⟨hh.ne,hh⟩

/-- For two disjoint lifted lines crossed in order, the strict shore
ahead of the later line is contained in that ahead of the earlier one. -/
theorem original_consecutive_transverse_shores_nest
    (c : Classes.Primitive Δ) (g u : Δ) (a : ℝ → ℍ) (ha : Isometry a)
    (s t r : ℝ) (hst : s < t) (htr : t < r)
    (hs : a s ∈ axisLift Δ c g) (ht : a t ∈ axisLift Δ c u)
    (hr₀ : a r ∉ axisLift Δ c g) (hr₁ : a r ∉ axisLift Δ c u)
    (hDisjoint : Disjoint (axisLift Δ c g) (axisLift Δ c u)) :
    originalOpenCutSide Δ c u (cutLiftSide Δ (a r) c u) ⊆
      originalOpenCutSide Δ c g (cutLiftSide Δ (a r) c g) := by
  let b := cutLiftSide Δ (a r) c u
  have hAt (v : ℝ) : a v ∈ originalOpenCutSide Δ c u b ↔ t < v :=
    original_open_shore_of_transverse_axis_iff_parameter Δ c u a ha t r htr ht hr₁ v
  have hOld : IsPreconnected (axisLift Δ c g) := by
    rw [axisLift_eq_normalized]
    exact isPreconnected_range (isometry_conjugateAxis _).continuous
  have hAvoid : a s ∉ originalOpenCutSide Δ c u b := fun h => hst.not_ge ((hAt s).mp h).le
  have hsNot : a s ∉ axisLift Δ c u := Set.disjoint_left.mp hDisjoint hs
  have hB : cutLiftSide Δ (a s) c u ≠ b := fun h => hAvoid ⟨hsNot,h⟩
  have hSide : axisLift Δ c g ⊆ originalOpenCutSide Δ c u (cutLiftSide Δ (a s) c u) :=
    original_connected_subset_open_cut_shore Δ c u _ hOld hDisjoint (a s) hs ⟨hsNot,rfl⟩
  have hDisj : Disjoint (originalOpenCutSide Δ c u b) (axisLift Δ c g) := by
    apply Set.disjoint_left.mpr
    intro x hx hg
    exact hB ((hSide hg).2.symm.trans hx.2)
  exact original_open_cut_shore_subset_of_disjoint_wall Δ c g u _ _ (a r) hDisj
    ((hAt r).mpr htr) ((original_open_shore_of_transverse_axis_iff_parameter Δ c g a ha
      s r (hst.trans htr) hs hr₀ r).mpr (hst.trans htr))

/-- Three actual successive crossed lifts give the two strict nested
inequalities and the original between-wall points needed for the
two-crossing straightening. -/
theorem actual_three_ordered_transverse_cut_walls_give_nesting
    (c : Classes.Primitive Δ) (g₀ g₁ g₂ : Δ) (a : ℝ → ℍ) (ha : Isometry a)
    (s₀ s₁ s₂ r : ℝ) (h₀₁ : s₀ < s₁) (h₁₂ : s₁ < s₂) (h₂r : s₂ < r)
    (hs₀ : a s₀ ∈ axisLift Δ c g₀) (hs₁ : a s₁ ∈ axisLift Δ c g₁)
    (hs₂ : a s₂ ∈ axisLift Δ c g₂)
    (hr₀ : a r ∉ axisLift Δ c g₀) (hr₁ : a r ∉ axisLift Δ c g₁)
    (hr₂ : a r ∉ axisLift Δ c g₂)
    (hd₀₁ : Disjoint (axisLift Δ c g₀) (axisLift Δ c g₁))
    (hd₁₂ : Disjoint (axisLift Δ c g₁) (axisLift Δ c g₂)) :
    let U₀ := originalOpenCutSide Δ c g₀ (cutLiftSide Δ (a r) c g₀)
    let U₁ := originalOpenCutSide Δ c g₁ (cutLiftSide Δ (a r) c g₁)
    let U₂ := originalOpenCutSide Δ c g₂ (cutLiftSide Δ (a r) c g₂)
    let q₀ := a ((s₀+s₁)/2)
    let q₁ := a ((s₁+s₂)/2)
    U₁ ⊆ U₀ ∧ U₂ ⊆ U₁ ∧ q₀ ∈ U₀ ∧ q₀ ∉ U₁ ∧ q₁ ∈ U₁ ∧ q₁ ∉ U₂ := by
  let S₀ := original_open_shore_of_transverse_axis_iff_parameter Δ c g₀ a ha
    s₀ r (h₀₁.trans (h₁₂.trans h₂r)) hs₀ hr₀
  let S₁ := original_open_shore_of_transverse_axis_iff_parameter Δ c g₁ a ha
    s₁ r (h₁₂.trans h₂r) hs₁ hr₁
  let S₂ := original_open_shore_of_transverse_axis_iff_parameter Δ c g₂ a ha
    s₂ r h₂r hs₂ hr₂
  exact ⟨original_consecutive_transverse_shores_nest Δ c g₀ g₁ a ha s₀ s₁ r
      h₀₁ (h₁₂.trans h₂r) hs₀ hs₁ hr₀ hr₁ hd₀₁,
    original_consecutive_transverse_shores_nest Δ c g₁ g₂ a ha s₁ s₂ r
      h₁₂ h₂r hs₁ hs₂ hr₁ hr₂ hd₁₂,
    (S₀ _).mpr (by linarith only [h₀₁]),
    (S₁ _).not.mpr (by linarith only [h₀₁]),
    (S₁ _).mpr (by linarith only [h₁₂]),
    (S₂ _).not.mpr (by linarith only [h₁₂])⟩

end WP.Geometry.HyperbolicModel.FiniteCut
