import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRayBound
import Batteries.Tactic.OpenPrivate

/-! The total expected number of exceptional ray positions is at most the
sum of the corresponding tree probabilities. This step removes both marks
and the root orientation without a union bound over their possible values. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open Boltzmann
open private spatialVertexFintype pairNonempty unsigned_marginal from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepointMarginals

attribute [local instance] spatialVertexFintype pairNonempty

theorem tree_fraction (n : ℕ) (S : Finset (PlaneLabelledTree (n + 1))) :
    empirical n {x | x.1.1 ∈ S} = treeFrequency S := by
  classical
  have hm := unsigned_marginal (Nat.succ_pos n)
    (fun q => Function.const (PlaneTreePoint q × PlaneTreePoint q) q)
  simp only [PMF.map_const] at hm
  have he : (PMF.uniformOfFintype (Input n)).map (fun x => x.1.1) =
      uniformPlaneLabelledTree (n + 1) := by simpa using hm
  change ((PMF.uniformOfFintype (Input n)).toOuterMeasure
    ((fun x : Input n => x.1.1) ⁻¹' (S : Set _))).toReal = _
  rw [← PMF.toOuterMeasure_map_apply, he, PMF.toOuterMeasure_apply_finset,
    uniformPlaneLabelledTree, treeFrequency]
  simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]

private theorem empirical_sum {ι : Type} (n : ℕ) (F : Finset ι) (S : ι → Set (Input n)) :
    ∑ i ∈ F, empirical n (S i) =
      (∑ x : Input n, ∑ i ∈ F, (S i).indicator (fun _ => (1 : ℝ)) x) /
        Nat.card (Input n) := by
  classical
  rw [Finset.sum_comm (s := Finset.univ), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [empirical_eq_card]
  congr 1
  let G := Finset.univ.filter fun x => x ∈ S i
  have he : (G : Set (Input n)) = S i := by ext; simp [G]
  rw [← he, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  simp [indicator]

theorem raySum_le_grid {α : Type} {A : ℝ} {k j n : ℕ} (F : Finset α)
    (S : α → Finset (PlaneLabelledTree (n + 1)))
    (h : ∀ x : Input n, ∃ g : ℕ → α,
      (∀ i < 2 ^ j, rayEvent A k j i n x → g i ∈ F ∧ x.1.1 ∈ S (g i)) ∧
      ∀ i < 2 ^ j, ∀ l < 2 ^ j, rayEvent A k j i n x → rayEvent A k j l n x →
        g i = g l → i = l) :
    raySum A k j n ≤ ∑ a ∈ F, treeFrequency (S a) := by
  classical
  let E (i : ℕ) := {x | rayEvent A k j i n x}
  let D (a : α) := {x : Input n | x.1.1 ∈ S a}
  have hf (a : α) : treeFrequency (S a) = empirical n (D a) := (tree_fraction _ _).symm
  simp only [hf]
  unfold raySum rayFraction
  rw [empirical_sum n _ E, empirical_sum n _ D]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro x _
  obtain ⟨g, hg, hi⟩ := h x
  simp only [indicator]
  rw [Finset.sum_boole, Finset.sum_boole]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn g
  · intro i hmem
    obtain ⟨hir, hie⟩ := Finset.mem_filter.mp hmem
    exact Finset.mem_filter.mpr (hg i (Finset.mem_range.mp hir) hie)
  intro i hmi l hml he
  obtain ⟨hir, hie⟩ := Finset.mem_filter.mp hmi
  obtain ⟨hlr, hle⟩ := Finset.mem_filter.mp hml
  exact hi _ (Finset.mem_range.mp hir) _ (Finset.mem_range.mp hlr) hie hle he

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
