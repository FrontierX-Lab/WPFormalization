import Papers.WP.Proof.Topology.LineDisk.ClosedDiskCurve

noncomputable section
open Set Metric Filter
open scoped Topology

namespace WP.Topology.LineDiskCompactification

/-- Compactification with arbitrary endpoint limits, allowing equal endpoints
and a noninjective real-line curve. -/
def intervalCurveBetween (g : C(ℝ, ℂ)) (u v : ℂ)
    (hbot : Tendsto g atBot (𝓝 u)) (htop : Tendsto g atTop (𝓝 v)) : C(unitInterval, ℂ) where
  toFun t := extendFrom (Ioo (0 : ℝ) 1) (reparametrizedLine g) t.val
  continuous_toFun :=
    (continuousOn_Icc_extendFrom_Ioo (continuousOn_reparametrizedLine g)
      (hbot.comp lineParameter_at_left) (htop.comp lineParameter_at_right)).comp_continuous
      continuous_subtype_val (fun t => t.property)

@[simp] theorem intervalCurveBetween_zero (g : C(ℝ, ℂ)) (u v : ℂ)
    (hbot : Tendsto g atBot (𝓝 u)) (htop : Tendsto g atTop (𝓝 v)) :
    intervalCurveBetween g u v hbot htop 0 = u :=
  eq_lim_at_left_extendFrom_Ioo (by norm_num) (hbot.comp lineParameter_at_left)

@[simp] theorem intervalCurveBetween_one (g : C(ℝ, ℂ)) (u v : ℂ)
    (hbot : Tendsto g atBot (𝓝 u)) (htop : Tendsto g atTop (𝓝 v)) :
    intervalCurveBetween g u v hbot htop 1 = v :=
  eq_lim_at_right_extendFrom_Ioo (by norm_num) (htop.comp lineParameter_at_right)

theorem intervalCurveBetween_on_interior (g : C(ℝ, ℂ)) (u v : ℂ)
    (hbot : Tendsto g atBot (𝓝 u)) (htop : Tendsto g atTop (𝓝 v))
    (t : unitInterval) (ht : t ∈ Ioo (0 : unitInterval) 1) :
    intervalCurveBetween g u v hbot htop t = g (lineParameter t.val) :=
  extendFrom_eq (subset_closure ht) (continuousOn_reparametrizedLine g t.val ht)

theorem intervalCurveBetween_interior_image (g : C(ℝ, ℂ)) (u v : ℂ)
    (hbot : Tendsto g atBot (𝓝 u)) (htop : Tendsto g atTop (𝓝 v)) :
    intervalCurveBetween g u v hbot htop '' Ioo (0 : unitInterval) 1 = Set.range g := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨lineParameter t.val, (intervalCurveBetween_on_interior g u v hbot htop t ht).symm⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨t, ht, hx⟩ := lineParameter_surjOn (Set.mem_univ x)
    let s : unitInterval := ⟨t, ht.1.le, ht.2.le⟩
    have hs : s ∈ Ioo (0 : unitInterval) 1 := ht
    refine ⟨s, hs, ?_⟩
    rw [intervalCurveBetween_on_interior g u v hbot htop s hs]
    exact congrArg g hx

theorem intervalCurveBetween_norm_le (g : C(ℝ, ℂ)) (u v : ℂ)
    (hbot : Tendsto g atBot (𝓝 u)) (htop : Tendsto g atTop (𝓝 v))
    (hnorm : ∀ x, ‖g x‖ < 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (t : unitInterval) :
    ‖intervalCurveBetween g u v hbot htop t‖ ≤ 1 := by
  by_cases ht0 : t = 0
  · simp [ht0, hu]
  by_cases ht1 : t = 1
  · simp [ht1, hv]
  rw [intervalCurveBetween_on_interior g u v hbot htop t (interior_of_ne_endpoints ht0 ht1)]
  exact (hnorm _).le

/-- Actual closed-disk path with the same full interior range and the exact
prescribed boundary values in a common ambient coordinate system. -/
def closedDiskCurveBetween (g : C(ℝ, ℂ)) (u v : ℂ)
    (hbot : Tendsto g atBot (𝓝 u)) (htop : Tendsto g atTop (𝓝 v))
    (hnorm : ∀ x, ‖g x‖ < 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    C(unitInterval, closedBall (0 : ℂ) 1) where
  toFun t := ⟨intervalCurveBetween g u v hbot htop t,
    by simpa only [mem_closedBall, dist_zero_right] using
      intervalCurveBetween_norm_le g u v hbot htop hnorm hu hv t⟩
  continuous_toFun := (intervalCurveBetween g u v hbot htop).continuous.subtype_mk _

@[simp] theorem closedDiskCurveBetween_zero (g : C(ℝ, ℂ)) (u v : ℂ)
    (hbot : Tendsto g atBot (𝓝 u)) (htop : Tendsto g atTop (𝓝 v))
    (hnorm : ∀ x, ‖g x‖ < 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (closedDiskCurveBetween g u v hbot htop hnorm hu hv 0).val = u :=
  intervalCurveBetween_zero g u v hbot htop

@[simp] theorem closedDiskCurveBetween_one (g : C(ℝ, ℂ)) (u v : ℂ)
    (hbot : Tendsto g atBot (𝓝 u)) (htop : Tendsto g atTop (𝓝 v))
    (hnorm : ∀ x, ‖g x‖ < 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (closedDiskCurveBetween g u v hbot htop hnorm hu hv 1).val = v :=
  intervalCurveBetween_one g u v hbot htop

theorem closedDiskCurveBetween_interior (g : C(ℝ, ℂ)) (u v : ℂ)
    (hbot : Tendsto g atBot (𝓝 u)) (htop : Tendsto g atTop (𝓝 v))
    (hnorm : ∀ x, ‖g x‖ < 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (t : unitInterval) (ht : t ∈ Ioo (0 : unitInterval) 1) :
    (closedDiskCurveBetween g u v hbot htop hnorm hu hv t).val ∈ ball (0 : ℂ) 1 := by
  simp only [closedDiskCurveBetween, ContinuousMap.coe_mk, mem_ball, dist_zero_right]
  rw [intervalCurveBetween_on_interior g u v hbot htop t ht]
  exact hnorm _

theorem closedDiskCurveBetween_interior_image (g : C(ℝ, ℂ)) (u v : ℂ)
    (hbot : Tendsto g atBot (𝓝 u)) (htop : Tendsto g atTop (𝓝 v))
    (hnorm : ∀ x, ‖g x‖ < 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (fun t => (closedDiskCurveBetween g u v hbot htop hnorm hu hv t).val) ''
      Ioo (0 : unitInterval) 1 = Set.range g :=
  intervalCurveBetween_interior_image g u v hbot htop

/-- Arbitrary boundary endpoints, including the case `u = v`; injectivity is
not required of the input line or asserted of this second crossing path. -/
theorem exists_closedDiskCurveBetween (g : C(ℝ, ℂ)) (u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hnorm : ∀ x, ‖g x‖ < 1)
    (hbot : Tendsto g atBot (𝓝 u)) (htop : Tendsto g atTop (𝓝 v)) :
    ∃ b : C(unitInterval, closedBall (0 : ℂ) 1), (b 0).val = u ∧ (b 1).val = v ∧
      (∀ t ∈ Ioo (0 : unitInterval) 1, (b t).val ∈ ball (0 : ℂ) 1) ∧
      (fun t => (b t).val) '' Ioo (0 : unitInterval) 1 = Set.range g :=
  ⟨closedDiskCurveBetween g u v hbot htop hnorm hu hv,
    closedDiskCurveBetween_zero g u v hbot htop hnorm hu hv,
    closedDiskCurveBetween_one g u v hbot htop hnorm hu hv,
    closedDiskCurveBetween_interior g u v hbot htop hnorm hu hv,
    closedDiskCurveBetween_interior_image g u v hbot htop hnorm hu hv⟩

end WP.Topology.LineDiskCompactification
