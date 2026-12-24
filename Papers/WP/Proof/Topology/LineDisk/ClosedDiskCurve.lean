import Papers.WP.Proof.Topology.LineDisk.IntervalCurve

noncomputable section
open Set Metric Filter
open scoped Topology

namespace WP.Topology.LineDiskCompactification

theorem interior_of_ne_endpoints {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    t ∈ Ioo (0 : unitInterval) 1 :=
  ⟨lt_of_le_of_ne t.property.1 h0.symm, lt_of_le_of_ne t.property.2 h1⟩

theorem intervalCurve_norm_le (g : C(ℝ, ℂ)) (hbot : Tendsto g atBot (𝓝 (-1 : ℂ)))
    (htop : Tendsto g atTop (𝓝 (1 : ℂ))) (hnorm : ∀ x, ‖g x‖ < 1) (t : unitInterval) :
    ‖intervalCurve g hbot htop t‖ ≤ 1 := by
  by_cases ht0 : t = 0
  · simp [ht0]
  by_cases ht1 : t = 1
  · simp [ht1]
  rw [intervalCurve_on_interior g hbot htop t (interior_of_ne_endpoints ht0 ht1)]
  exact (hnorm _).le

theorem intervalCurve_norm_lt_iff (g : C(ℝ, ℂ)) (hbot : Tendsto g atBot (𝓝 (-1 : ℂ)))
    (htop : Tendsto g atTop (𝓝 (1 : ℂ))) (hnorm : ∀ x, ‖g x‖ < 1) (t : unitInterval) :
    ‖intervalCurve g hbot htop t‖ < 1 ↔ t ∈ Ioo (0 : unitInterval) 1 := by
  constructor
  · intro h
    apply interior_of_ne_endpoints
    · intro ht
      simp only [ht, intervalCurve_zero, norm_neg, norm_one, lt_self_iff_false] at h
    · intro ht
      simp only [ht, intervalCurve_one, norm_one, lt_self_iff_false] at h
  · intro ht
    rw [intervalCurve_on_interior g hbot htop t ht]
    exact hnorm _

theorem intervalCurve_eq_neg_one_iff (g : C(ℝ, ℂ)) (hbot : Tendsto g atBot (𝓝 (-1 : ℂ)))
    (htop : Tendsto g atTop (𝓝 (1 : ℂ))) (hnorm : ∀ x, ‖g x‖ < 1) (t : unitInterval) :
    intervalCurve g hbot htop t = -1 ↔ t = 0 := by
  constructor
  · intro he
    by_contra ht0
    by_cases ht1 : t = 1
    · simp only [ht1, intervalCurve_one] at he
      norm_num at he
    · have hlt := (intervalCurve_norm_lt_iff g hbot htop hnorm t).mpr
        (interior_of_ne_endpoints ht0 ht1)
      simp only [he, norm_neg, norm_one, lt_self_iff_false] at hlt
  · rintro rfl
    exact intervalCurve_zero g hbot htop

theorem intervalCurve_eq_one_iff (g : C(ℝ, ℂ)) (hbot : Tendsto g atBot (𝓝 (-1 : ℂ)))
    (htop : Tendsto g atTop (𝓝 (1 : ℂ))) (hnorm : ∀ x, ‖g x‖ < 1) (t : unitInterval) :
    intervalCurve g hbot htop t = 1 ↔ t = 1 := by
  constructor
  · intro he
    by_contra ht1
    by_cases ht0 : t = 0
    · simp only [ht0, intervalCurve_zero] at he
      norm_num at he
    · have hlt := (intervalCurve_norm_lt_iff g hbot htop hnorm t).mpr
        (interior_of_ne_endpoints ht0 ht1)
      simp only [he, norm_one, lt_self_iff_false] at hlt
  · rintro rfl
    exact intervalCurve_one g hbot htop

/-- Distinct endpoint limits and strict interior norm prevent new
self-intersections at infinity; all remaining equality reduces to the given
injectivity on the actual whole real line. -/
theorem intervalCurve_injective (g : C(ℝ, ℂ)) (hbot : Tendsto g atBot (𝓝 (-1 : ℂ)))
    (htop : Tendsto g atTop (𝓝 (1 : ℂ))) (hnorm : ∀ x, ‖g x‖ < 1)
    (hinj : Function.Injective g) : Function.Injective (intervalCurve g hbot htop) := by
  intro s t he
  by_cases hs0 : s = 0
  · subst s
    exact ((intervalCurve_eq_neg_one_iff g hbot htop hnorm t).mp
      (he.symm.trans (intervalCurve_zero g hbot htop))).symm
  by_cases hs1 : s = 1
  · subst s
    exact ((intervalCurve_eq_one_iff g hbot htop hnorm t).mp
      (he.symm.trans (intervalCurve_one g hbot htop))).symm
  have hs : s ∈ Ioo (0 : unitInterval) 1 := interior_of_ne_endpoints hs0 hs1
  have ht : t ∈ Ioo (0 : unitInterval) 1 := by
    apply (intervalCurve_norm_lt_iff g hbot htop hnorm t).mp
    rw [← he]
    exact (intervalCurve_norm_lt_iff g hbot htop hnorm s).mpr hs
  rw [intervalCurve_on_interior g hbot htop s hs,
    intervalCurve_on_interior g hbot htop t ht] at he
  exact Subtype.ext (lineParameter_injOn hs ht (hinj he))

/-- The actual continuous map into the actual closed complex unit disk. -/
def closedDiskCurve (g : C(ℝ, ℂ)) (hbot : Tendsto g atBot (𝓝 (-1 : ℂ)))
    (htop : Tendsto g atTop (𝓝 (1 : ℂ))) (hnorm : ∀ x, ‖g x‖ < 1) :
    C(unitInterval, closedBall (0 : ℂ) 1) where
  toFun t := ⟨intervalCurve g hbot htop t,
    by simpa only [mem_closedBall, dist_zero_right] using intervalCurve_norm_le g hbot htop hnorm t⟩
  continuous_toFun := (intervalCurve g hbot htop).continuous.subtype_mk _

@[simp] theorem closedDiskCurve_zero (g : C(ℝ, ℂ)) (hbot : Tendsto g atBot (𝓝 (-1 : ℂ)))
    (htop : Tendsto g atTop (𝓝 (1 : ℂ))) (hnorm : ∀ x, ‖g x‖ < 1) :
    (closedDiskCurve g hbot htop hnorm 0).val = -1 := intervalCurve_zero g hbot htop

@[simp] theorem closedDiskCurve_one (g : C(ℝ, ℂ)) (hbot : Tendsto g atBot (𝓝 (-1 : ℂ)))
    (htop : Tendsto g atTop (𝓝 (1 : ℂ))) (hnorm : ∀ x, ‖g x‖ < 1) :
    (closedDiskCurve g hbot htop hnorm 1).val = 1 := intervalCurve_one g hbot htop

theorem closedDiskCurve_injective (g : C(ℝ, ℂ)) (hbot : Tendsto g atBot (𝓝 (-1 : ℂ)))
    (htop : Tendsto g atTop (𝓝 (1 : ℂ))) (hnorm : ∀ x, ‖g x‖ < 1)
    (hinj : Function.Injective g) : Function.Injective (closedDiskCurve g hbot htop hnorm) := by
  intro s t he
  exact intervalCurve_injective g hbot htop hnorm hinj (congrArg Subtype.val he)

theorem closedDiskCurve_interior (g : C(ℝ, ℂ)) (hbot : Tendsto g atBot (𝓝 (-1 : ℂ)))
    (htop : Tendsto g atTop (𝓝 (1 : ℂ))) (hnorm : ∀ x, ‖g x‖ < 1)
    (t : unitInterval) (ht : t ∈ Ioo (0 : unitInterval) 1) :
    (closedDiskCurve g hbot htop hnorm t).val ∈ ball (0 : ℂ) 1 := by
  simpa only [closedDiskCurve, ContinuousMap.coe_mk, mem_ball, dist_zero_right] using
    (intervalCurve_norm_lt_iff g hbot htop hnorm t).mpr ht

theorem closedDiskCurve_interior_image (g : C(ℝ, ℂ)) (hbot : Tendsto g atBot (𝓝 (-1 : ℂ)))
    (htop : Tendsto g atTop (𝓝 (1 : ℂ))) (hnorm : ∀ x, ‖g x‖ < 1) :
    (fun t => (closedDiskCurve g hbot htop hnorm t).val) '' Ioo (0 : unitInterval) 1 =
      Set.range g := intervalCurve_interior_image g hbot htop

/-- Exact constructor for the compactified simple whole line needed by the
hyperbolic crosscut argument. -/
theorem exists_closedDiskCurve (g : C(ℝ, ℂ))
    (hnorm : ∀ x, ‖g x‖ < 1) (hbot : Tendsto g atBot (𝓝 (-1 : ℂ)))
    (htop : Tendsto g atTop (𝓝 (1 : ℂ))) (hinj : Function.Injective g) :
    ∃ a : C(unitInterval, closedBall (0 : ℂ) 1), Function.Injective a ∧
      (a 0).val = -1 ∧ (a 1).val = 1 ∧
      (∀ t ∈ Ioo (0 : unitInterval) 1, (a t).val ∈ ball (0 : ℂ) 1) ∧
      (fun t => (a t).val) '' Ioo (0 : unitInterval) 1 = Set.range g :=
  ⟨closedDiskCurve g hbot htop hnorm, closedDiskCurve_injective g hbot htop hnorm hinj,
    closedDiskCurve_zero g hbot htop hnorm, closedDiskCurve_one g hbot htop hnorm,
    closedDiskCurve_interior g hbot htop hnorm, closedDiskCurve_interior_image g hbot htop hnorm⟩

end WP.Topology.LineDiskCompactification
