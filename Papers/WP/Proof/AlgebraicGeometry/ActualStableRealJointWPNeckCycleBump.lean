import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleMixture

/-! A bump pulled through an injective continuous coordinate map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
open Physical.Surgery


theorem coordinate_bump {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
    {x : Y} {U : Set Y} (hU : U ∈ 𝓝 x) (c : Y → E)
    (hc : ∀ y ∈ U, ContinuousAt c y) (hi : InjOn c U) :
    ∃ b : Y → ℝ, 1 < b x ∧ ∀ y, 0 ≤ b y ∧ ContinuousAt b y ∧ (b y ≠ 0 → y ∈ U) ∧
      ((b =ᶠ[𝓝 y] 0) ∨ (y ∈ U ∧ ∃ L : E → ℝ, ContDiff ℝ 1 L ∧ b =ᶠ[𝓝 y] L ∘ c)) := by
  classical
  obtain ⟨K,⟨hK,hk⟩,hku⟩ := (compact_basis_nhds x).mem_iff.mp hU
  have hs : IsClosed (c '' (K \ interior K)) :=
    ((hk.diff isOpen_interior).image_of_continuousOn
      (fun y hy => (hc y (hku hy.1)).continuousWithinAt)).isClosed
  have hn : c x ∉ c '' (K \ interior K) := by
    rintro ⟨y,⟨hy,hy'⟩,h⟩
    exact hy' (by rw [hi (hku hy) (mem_of_mem_nhds hU) h]; exact mem_interior_iff_mem_nhds.mpr hK)
  obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp (hs.isOpen_compl.mem_nhds hn)
  let ψ : ContDiffBump (c x) := ⟨r/4,r/2,by positivity,by linarith⟩
  let L : E → ℝ := fun t => 2 * ψ t
  have hL : ContDiff ℝ 1 L := contDiff_const.mul ψ.contDiff
  let b := K.indicator (L ∘ c)
  refine ⟨b,?_,?_⟩
  · rw [show b x = L (c x) from indicator_of_mem (mem_of_mem_nhds hK) _]
    unfold L
    rw [ψ.eventuallyEq_one.self_of_nhds]
    norm_num
  intro y
  have hh : (b =ᶠ[𝓝 y] 0) ∨ (y ∈ U ∧ b =ᶠ[𝓝 y] L ∘ c) := by
    by_cases hy : y ∈ K
    · by_cases hiy : y ∈ interior K
      · have h' : ∀ᶠ z in 𝓝 y, z ∈ K := mem_interior_iff_mem_nhds.mp hiy
        exact Or.inr ⟨hku hy,h'.mono fun z hz => indicator_of_mem hz _⟩
      have hs' : r ≤ dist (c y) (c x) := by
        by_contra! h
        exact hd (mem_ball.mpr h) ⟨y,⟨hy,hiy⟩,rfl⟩
      have hd' : ψ.rOut < dist (c y) (c x) := by change r/2 < _; linarith
      left
      filter_upwards [((hc y (hku hy)).dist continuousAt_const).eventually
        (lt_mem_nhds hd')] with z hz
      by_cases h : z ∈ K
      · simp [b,h,L,ψ.zero_of_le_dist hz.le]
      exact indicator_of_notMem h _
    exact Or.inl ((hk.isClosed.isOpen_compl.eventually_mem hy).mono fun z hz =>
      indicator_of_notMem hz _)
  rcases hh with h|⟨hy,h⟩
  · exact ⟨by simp [h.self_of_nhds],continuousAt_const.congr_of_eventuallyEq h,
      fun he => (he h.self_of_nhds).elim,Or.inl h⟩
  refine ⟨?_,(hL.continuous.continuousAt.comp (hc y hy)).congr_of_eventuallyEq h,
    fun _ => hy,Or.inr ⟨hy,L,hL,h⟩⟩
  rw [h.self_of_nhds]
  exact mul_nonneg (by norm_num) ψ.nonneg

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
