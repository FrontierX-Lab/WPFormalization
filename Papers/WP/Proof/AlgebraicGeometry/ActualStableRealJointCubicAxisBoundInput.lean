import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicAxisBoundString
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstActual

/-! Only positive lists of length two through half the genus still need geometric input. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.AxisBound

open Universal

open WP.Analysis.DifferentialPolynomials
local notation "P" => topologicalPsiTheory

def Tests (g : ℕ) : Prop :=
  ∀ (p : List ℕ) (n : ℕ), 2 ≤ p.length → p.length ≤ (g - 1) / 2 →
    (∀ i ∈ p, 1 ≤ i) → p.sum ≤ WP.dimension g (p.length + n) →
    mixedGap P g (p ++ List.replicate n 0) (WP.dimension g (p.length + n) - p.sum) = 0

def active : List ℕ → ℕ
  | [] => 0
  | i :: d => (if i = 0 then 0 else 1) + active d

theorem active_le (d : List ℕ) : active d ≤ d.length := by
  induction d with
  | nil => exact le_rfl
  | cons i d ih =>
    rw [active,List.length_cons]
    split <;> omega

theorem active_lower (d : List ℕ) {j : ℕ} (hj : j < d.length) (h : d[j]! ≠ 0) :
    active (d.set j (d[j]! - 1)) ≤ active d ∧
      (d.set j (d[j]! - 1)).sum + 1 = d.sum := by
  induction d generalizing j with
  | nil => simp at hj
  | cons i d ih =>
    cases j with
    | zero =>
      simp only [List.getElem!_cons_zero] at h ⊢
      simp only [List.set_cons_zero,active,List.sum_cons]
      split_ifs <;> omega
    | succ j =>
      have hj' : j < d.length := by simpa using hj
      rw [List.getElem!_cons_succ] at h ⊢
      obtain ⟨ha,hb⟩ := ih hj' h
      rw [List.set_cons_succ,active,active,List.sum_cons,List.sum_cons]
      omega

private theorem collect (d : List ℕ) :
    ∃ (p : List ℕ) (n : ℕ), d.Perm (p ++ List.replicate n 0) ∧
      (∀ i ∈ p, 1 ≤ i) ∧ p.length = active d := by
  induction d with
  | nil => exact ⟨[],0,List.Perm.refl _,by simp,rfl⟩
  | cons i d ih =>
    obtain ⟨p,n,hp,hh,hl⟩ := ih
    by_cases hi : i = 0
    · subst i
      refine ⟨p,n+1,?_,hh,by simp [active,hl]⟩
      rw [List.replicate_succ]
      exact (hp.cons 0).trans List.perm_middle.symm
    refine ⟨i :: p,n,hp.cons i,?_,by simp [active,hi,hl,add_comm]⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · omega
    exact hh k h

theorem mixed_zero {g : ℕ} (hg : 3 ≤ g) (H : Tests g) (d : List ℕ) (m : ℕ)
    (ha : active d ≤ (g - 1) / 2) (hs : m + d.sum = (3 * g - 3) + d.length) :
    mixedGap P g d m = 0 := by
  obtain ⟨p,n,hp,hh,hl⟩ := collect d
  rw [mixed_perm P g hp]
  have hd := hp.length_eq
  have ht : d.sum = p.sum := by simpa using hp.sum_eq
  simp only [List.length_append,List.length_replicate] at hd
  match p with
  | [] =>
    have hm : m = (3 * g - 3) + n := by simp only [List.sum_nil,List.length_nil] at ht hd; omega
    rw [List.nil_append,hm,← series_zero]
    exact congrArg PowerSeries.constantCoeff (cusp_vanish P g hg n) |>.trans (map_zero _)
  | [k] =>
    simp only [List.sum_cons,List.length_cons,List.length_nil,List.sum_nil] at ht hd
    have hm : m + k = WP.dimension g (n+1) := by unfold WP.dimension; omega
    rw [show m = WP.dimension g (n+1) - k by omega]
    exact geometric_axis_gap g (by omega) n k (by omega)
  | k :: j :: p =>
    have hm : m + (k :: j :: p).sum = WP.dimension g ((k :: j :: p).length+n) := by
      unfold WP.dimension
      omega
    rw [show m = WP.dimension g ((k :: j :: p).length+n) - (k :: j :: p).sum by omega]
    exact H _ n (by simp) (by omega) hh (by omega)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.AxisBound
