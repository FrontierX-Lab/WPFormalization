import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSlopePivot

/-! Removing every pure tail from one layer of the original boundary tests. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Slope

open Universal Descendant

def Tests (g : ℕ) : Prop :=
  ∀ (m : ℤ) (d : List ℤ), 2 ≤ m → (∀ i ∈ d, 2 ≤ i ∧ i ≤ m) →
    (m :: d).sum = 3 * (g : ℤ) - 3 + (m :: d).length →
    (∃ i ∈ d, 3 ≤ i) →
    let L := (m + 1) :: d
    (2 * (g : ℝ) + L.length - 1) * geometricPsi g (0 :: L) = boundary geometricPsi g L

variable (P : PsiTheory) (g : ℕ) (hg : 3 ≤ g)

include hg

private theorem pure_tail (x : ℤ) (d : List ℤ) (hx : 2 ≤ x) (hd : ∀ i ∈ d, i = 2)
    (hs : (x :: d).sum = 3 * (g : ℤ) - 3 + (x :: d).length)
    (ih : ∀ e : List ℤ, e.length < d.length + 1 → geometricPsi g e = P.psi g e) :
    geometricPsi g (x :: d) = P.psi g (x :: d) := by
  have he := List.eq_replicate_of_mem hd
  rw [he]
  by_cases h : x = 2
  · exact narrow_agree P g _ (narrow_twos x _ (.inl (by omega)))
  have hu : d.sum = (d.length : ℤ) * 2 := by
    calc
      _ = (List.replicate d.length (2 : ℤ)).sum := congrArg List.sum he
      _ = _ := by simp
  rw [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,hu] at hs
  have ht := pivot P g hg x.toNat d.length (by omega) (by omega) ih
  simpa [signed,defect,Int.toNat_of_nonneg (by omega : 0 ≤ x),sub_eq_zero] using ht

private theorem test_value (hl : Lower P g) (h : Tests g) (x : ℤ) (d : List ℤ)
    (hx : 2 ≤ x) (hd : ∀ i ∈ d, 2 ≤ i ∧ i ≤ x)
    (hs : (x :: d).sum = 3 * (g : ℤ) - 3 + (x :: d).length)
    (ht : ∃ i ∈ d, 3 ≤ i) :
    geometricPsi g (0 :: (x+1) :: d) = P.psi g (0 :: (x+1) :: d) := by
  let L := (x+1) :: d
  have hp : ∀ i ∈ L, 2 ≤ i := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · omega
    exact (hd i hi).1
  have hq : 2 * (g : ℝ) + L.length - 1 ≠ 0 := by
    have h : (3 : ℝ) ≤ g := by exact_mod_cast hg
    linarith [Nat.cast_nonneg (α := ℝ) L.length]
  apply mul_left_cancel₀ hq
  exact (h x d hx hd hs ht).trans
    ((lower_boundary P g (by omega) hl L).trans (numerical_boundary P g (by omega) L hp).symm)

theorem layer (hl : Lower P g) (h : Tests g) (d : List ℤ) :
    geometricPsi g d = P.psi g d := by
  suffices ∀ n, ∀ e : List ℤ, e.length = n → geometricPsi g e = P.psi g e from this _ d rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have shorter : ∀ e : List ℤ, e.length < n → geometricPsi g e = P.psi g e :=
      fun e he => ih _ he e rfl
    let N := 3 * (g : ℤ) - 3 + n
    have aux : ∀ k : ℕ, ∀ x : ℤ, ∀ e : List ℤ, (x :: e).length = n → N - x < k →
        geometricPsi g (x :: e) = P.psi g (x :: e) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k hk =>
        intro x e hn hm
        refine reduce P geometricPsi_dilaton g _ (fun z hz => shorter z (by omega)) ?_
        intro hp hs _
        have hx := hp x List.mem_cons_self
        have hnn := List.sum_nonneg (l := e) fun i hi =>
          le_trans (by decide : (0 : ℤ) ≤ 2) (hp i (List.mem_cons_of_mem x hi))
        have hk₀ : 0 < k := by
          rw [List.sum_cons,hn] at hs
          unfold N at hm
          omega
        by_cases hb : ∃ i ∈ e, x < i
        · obtain ⟨i,hi,hix⟩ := hb
          have he := List.perm_cons_erase (List.mem_cons_of_mem x hi)
          exact use_permutation P he
            (hk (k-1) (by omega) i _ (he.length_eq.symm.trans hn) (by omega))
        have hd : ∀ i ∈ e, 2 ≤ i ∧ i ≤ x := fun i hi =>
          ⟨hp i (List.mem_cons_of_mem x hi),le_of_not_gt fun h' => hb ⟨i,hi,h'⟩⟩
        by_cases ht : ∃ i ∈ e, 3 ≤ i
        · refine raise P g x e (by unfold WP.Stable; omega)
            (test_value P g hg hl h x e hx hd hs ht) ?_
          intro z hz
          exact hk (k-1) (by omega) _ z (by simp [hz,← hn]) (by omega)
        refine pure_tail P g hg x e hx ?_ hs ?_
        · intro i hi
          have := (hd i hi).1
          exact le_antisymm (by by_contra! he; exact ht ⟨i,hi,by omega⟩) this
        rw [List.length_cons] at hn
        rwa [hn]
    rintro (_|⟨x,e⟩) hn
    · apply reduce P geometricPsi_dilaton g [] (fun z hz => shorter z (by omega))
      intro _ hs _
      simp at hs
      omega
    exact aux ((N-x).toNat + 1) x e hn (by omega)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Slope
