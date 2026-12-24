import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOperator
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! Only smaller stable children on the strictly positive cone contribute to a step. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

variable {V W : Family} {g : ℕ} {L : List ℝ}

def Agree (V W : Family) (d : ℕ) : Prop :=
  ∀ (k : ℕ) (M : List ℝ), WP.complexity k M.length < d →
    M ≠ [] → WP.Stable k M.length → (∀ x ∈ M, 0 < x) → V k M = W k M

theorem choose_positive (p : ℕ → Bool) (L : List ℝ) (hp : ∀ x ∈ L, 0 < x) :
    ∀ x ∈ choose p L, 0 < x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have h := List.mem_range.mp (List.mem_filter.mp hi).1
  simp only [h, getElem!_pos]
  exact hp _ (List.getElem_mem _)

theorem split_congr (h : Agree V W (WP.complexity g (L.length + 1)))
    (hp : ∀ y ∈ L, 0 < y) {k : ℕ} (hk : k ≤ g) (p : ℕ → Bool) (x : ℝ) :
    splitTerm V g k p x L = splitTerm W g k p x L := by
  apply integral_congr_ae
  filter_upwards [ray_pos] with t ht
  apply integral_congr_ae
  filter_upwards [ray_pos] with s hs
  have hc := choose_card p L
  unfold stable
  split
  next ha =>
    split
    next hb =>
      have h₁ := choose_positive p L hp
      have h₂ := choose_positive (fun j => !p j) L hp
      unfold WP.Stable at ha hb
      simp only [List.length_cons] at ha hb
      rw [h k (t :: choose p L) (by unfold WP.complexity; simp only [List.length_cons]; omega)
            (List.cons_ne_nil _ _) ha (by simpa [ht] using h₁),
          h (g-k) (s :: choose (fun j => !p j) L)
            (by unfold WP.complexity; simp only [List.length_cons]; omega)
            (List.cons_ne_nil _ _) hb (by simpa [hs] using h₂)]
    simp
  simp

theorem step_congr (h : Agree V W (WP.complexity g (L.length + 1)))
    (hp : ∀ y ∈ L, 0 < y) (x : ℝ) :
    step V g x L = step W g x L := by
  have he (j : Fin L.length) : edgeTerm V g x L j = edgeTerm W g x L j := by
    apply integral_congr_ae
    filter_upwards [ray_pos] with t ht
    have ha : ∀ u ∈ t :: L.eraseIdx j.val, 0 < u := by
      simp only [List.forall_mem_cons]
      exact ⟨ht, fun u hu => hp _ (List.mem_of_mem_eraseIdx hu)⟩
    unfold stable
    split
    next hs =>
      have hj := j.isLt
      have hh := hs
      unfold WP.Stable at hh
      rw [List.length_cons,List.length_eraseIdx_of_lt j.isLt] at hh
      rw [h g (t :: L.eraseIdx j.val) (by
        unfold WP.complexity
        rw [List.length_cons,List.length_eraseIdx_of_lt j.isLt]
        omega)
        (List.cons_ne_nil _ _) hs ha]
    rfl
  have hh : handleTerm V g x L = handleTerm W g x L := by
    unfold handleTerm
    split
    · rfl
    apply integral_congr_ae
    filter_upwards [ray_pos] with t ht
    apply integral_congr_ae
    filter_upwards [ray_pos] with s hs
    unfold stable
    split
    next hz =>
      rw [h (g-1) (t :: s :: L) (by
        unfold WP.complexity
        unfold WP.Stable at hz
        simp only [List.length_cons] at hz ⊢
        omega)
        (List.cons_ne_nil _ _) hz (by simpa [ht,hs] using hp)]
    rfl
  unfold step
  rw [hh,Finset.sum_congr rfl (fun j _ => he j)]
  congr 3
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun I _ => ?_
  exact split_congr h hp (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) _ x

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
