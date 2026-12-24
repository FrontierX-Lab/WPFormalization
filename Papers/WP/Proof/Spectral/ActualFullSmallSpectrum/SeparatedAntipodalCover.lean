import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Split antipodal strata give a continuous odd map by distances to their
two halves. This applies to strata open only in their own relative topology. -/

noncomputable section

open Set Metric

namespace WP.V5.Spectral.Classical

/-- Each separated half of an involution-invariant stratum gives an odd
coordinate. If the strata cover the space, the coordinates have no common
zero. -/
theorem exists_odd_continuous_map_of_separated_strata
    {X ι : Type*} [MetricSpace X] (j : X → X) (hj : Function.Involutive j)
    (hjIso : Isometry j) (A : ι → Set X)
    (hSep : ∀ i x, x ∈ A i → x ∉ closure (j '' A i))
    (hCover : ∀ x, ∃ i, x ∈ A i ∨ x ∈ j '' A i) :
    ∃ F : X → (ι → ℝ), Continuous F ∧ (∀ x, F (j x) = -F x) ∧ (∀ x, F x ≠ 0) := by
  let F (x : X) (i : ι) := infDist x (j '' A i) - infDist x (A i)
  have hContinuous : Continuous F := continuous_pi fun i =>
    (continuous_infDist_pt (j '' A i)).sub (continuous_infDist_pt (A i))
  have hOdd (x : X) : F (j x) = -F x := by
    funext i
    change infDist (j x) (j '' A i) - infDist (j x) (A i) =
      -(infDist x (j '' A i) - infDist x (A i))
    have hImage : j '' (j '' A i) = A i := by
      ext p
      constructor
      · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
        simpa only [hj r] using hr
      · intro hp
        exact ⟨j p, ⟨p, hp, rfl⟩, hj p⟩
    have hDist := infDist_image (x := x) (t := j '' A i) hjIso
    rw [hImage] at hDist
    rw [hDist, infDist_image hjIso, neg_sub]
  have hPositive (i : ι) (x : X) (hx : x ∈ A i) : 0 < F x i := by
    change 0 < infDist x (j '' A i) - infDist x (A i)
    rw [infDist_zero_of_mem hx, sub_zero]
    exact (infDist_pos_iff_notMem_closure ⟨j x, mem_image_of_mem j hx⟩).mp (hSep i x hx)
  refine ⟨F, hContinuous, hOdd, ?_⟩
  intro x hz
  obtain ⟨i, hx | ⟨y, hy, rfl⟩⟩ := hCover x
  · exact (hPositive i x hx).ne' (congrFun hz i)
  · have hy0 : F y i ≠ 0 := (hPositive i y hy).ne'
    have he := congrFun (hOdd y) i
    exact hy0 (neg_eq_zero.mp (he.symm.trans (congrFun hz i)))

end WP.V5.Spectral.Classical
