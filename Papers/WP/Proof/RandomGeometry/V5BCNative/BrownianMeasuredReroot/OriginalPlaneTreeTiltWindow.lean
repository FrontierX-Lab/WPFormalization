import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTiltOccupancy
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTiltCatalan
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeReadoutInjective

/-! Removing the Boltzmann mass by choosing a size in each fourth-power window. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

theorem original_size {n : ℕ} (q : PlaneLabelledTree n) :
    (originalPlaneSpatialTree q).numNodes = n := by
  have h (t : Forest) : (planeMarkOrder t).length = t.numNodes := by
    induction t with
    | nil => rfl
    | node m l r hl hr => simp [planeMarkOrder, hl, hr]
  rw [← h, originalPlaneSpatialTree_markOrder, List.length_ofFn]

private def originalTree (p : Σ n, PlaneLabelledTree n) := originalPlaneSpatialTree p.2

private theorem originalTree_inj : Function.Injective originalTree := by
  rintro ⟨n, q⟩ ⟨m, q'⟩ h
  change originalPlaneSpatialTree q = originalPlaneSpatialTree q' at h
  have hnm := congrArg BinaryTree.numNodes h
  rw [original_size, original_size] at hnm
  subst m
  have he := originalPlaneSpatialContour_input_injective n
    (a₁ := q) (a₂ := q') (congrArg (fun t => originalPlaneSpatialContour t 0) h)
  rw [he]

def highSet (R u n : ℕ) : Finset (PlaneLabelledTree n) :=
  Finset.univ.filter fun q => u ≤ occupancy (originalPlaneSpatialTree q) R

def frequency (R u n : ℕ) : ℝ :=
  ((highSet R u n).card : ℝ) / Fintype.card (PlaneLabelledTree n)

private theorem window_sum (K R u : ℕ) :
    (weight (3 * R) ^ u - 1) * (∑ n ∈ window K, sizeMass n * frequency R u n) ≤
      4 / (((R : ℝ) + 2) * (R + 1)) := by
  let S := (window K).sigma (highSet R u)
  let F := S.image originalTree
  have hF : F.filter (fun t => u ≤ occupancy t R) = F := by
    apply Finset.filter_true_of_mem
    intro t ht
    obtain ⟨⟨n, q⟩, hq, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
  have h := occupancy_tail F R u
  rw [hF, show F = S.image originalTree from rfl,
    Finset.sum_image originalTree_inj.injOn, show S = (window K).sigma (highSet R u) from rfl,
    Finset.sum_sigma] at h
  simp only [originalTree, original_size, Finset.sum_const, nsmul_eq_mul] at h
  have hmass (n : ℕ) : sizeMass n * frequency R u n =
      ((highSet R u n).card : ℝ) * (1 / 12 ^ n) := by
    have hc : (Fintype.card (PlaneLabelledTree n) : ℝ) ≠ 0 := by
      have : Nonempty (PlaneLabelledTree n) :=
        ⟨(uniformPlaneLabelledTree n).support_nonempty.choose⟩
      positivity
    rw [sizeMass, frequency]
    field_simp
  simp_rw [hmass]
  exact h

theorem window_tail {K : ℕ} (hK : 0 < K) (R u : ℕ) :
    ∃ n ∈ window K, (weight (3 * R) ^ u - 1) * frequency R u n ≤
      12 * (K : ℝ) ^ 2 * (4 / (((R : ℝ) + 2) * (R + 1))) := by
  let A := weight (3 * R) ^ u - 1
  let C := 4 / (((R : ℝ) + 2) * (R + 1))
  have hn : (window K).Nonempty := ⟨K ^ 4, Finset.mem_Ico.mpr
    ⟨le_rfl, by have h : 0 < K ^ 4 := by positivity
                omega⟩⟩
  by_contra! hf
  have hs : 12 * (K : ℝ) ^ 2 * C * (∑ n ∈ window K, sizeMass n) <
      A * (∑ n ∈ window K, sizeMass n * frequency R u n) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty hn ?_
    intro n h
    have hc : 0 < sizeMass n := by
      have h' := sizeMass_lower ((show 0 < K ^ 4 by positivity).trans_le
        (Finset.mem_Ico.mp h).1)
      exact pos_of_mul_pos_right (zero_lt_one.trans_le h') (by positivity)
    rw [mul_left_comm A, mul_comm _ (sizeMass n)]
    exact mul_lt_mul_of_pos_left (hf n h) hc
  have hlow : C ≤ 12 * (K : ℝ) ^ 2 * C * (∑ n ∈ window K, sizeMass n) := by
    linarith only [mul_le_mul_of_nonneg_left (sizeMass_window hK)
      (show 0 ≤ C by unfold C; positivity)]
  exact (not_lt_of_ge (window_sum K R u)) (hlow.trans_lt hs)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
