import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSlopeBalance
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSlopeDiagonal

/-! Boundary tests with large exponents differing by at least two. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Slope

open Universal Descendant

/-- Nonuniformity among the exponents strictly larger than two. -/
def MixedTests (g : ℕ) : Prop :=
  ∀ (m : ℤ) (d : List ℤ), 2 ≤ m → (∀ i ∈ d, 2 ≤ i ∧ i ≤ m) →
    (m :: d).sum = 3 * (g : ℤ) - 3 + (m :: d).length →
    (∃ i ∈ d, 3 ≤ i ∧ i + 2 ≤ m) →
    let L := (m + 1) :: d
    (2 * (g : ℝ) + L.length - 1) * geometricPsi g (0 :: L) = boundary geometricPsi g L

variable (P : PsiTheory) (g : ℕ) (hg : 3 ≤ g) (hl : Lower P g) (h : MixedTests g)

include hg hl h

private theorem regular (x : ℤ) (d : List ℤ)
    (hx : 2 ≤ x) (hd : ∀ i ∈ d, 2 ≤ i ∧ i ≤ x)
    (hs : (x :: d).sum = 3 * (g : ℤ) - 3 + (x :: d).length)
    (hn : ¬ Balanced x (x :: d))
    (ih : ∀ e : List ℤ, e.length = d.length →
      geometricPsi g ((x+1) :: e) = P.psi g ((x+1) :: e)) :
    geometricPsi g (x :: d) = P.psi g (x :: d) := by
  obtain ⟨i,hi,h₃,hx'⟩ : ∃ i ∈ d, 3 ≤ i ∧ i + 2 ≤ x := by
    by_contra! hz
    apply hn
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨hx,le_rfl,by omega⟩
    exact ⟨(hd i hi).1,(hd i hi).2,fun hu => by have := hz i hi hu; omega⟩
  apply raise P g x d (by unfold WP.Stable; omega) _ ih
  let L := (x+1) :: d
  have hp : ∀ j ∈ L, 2 ≤ j := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · omega
    exact (hd j hj).1
  have hq : 2 * (g : ℝ) + L.length - 1 ≠ 0 := by
    have h : (3 : ℝ) ≤ g := by exact_mod_cast hg
    linarith [Nat.cast_nonneg (α := ℝ) L.length]
  apply mul_left_cancel₀ hq
  exact (h x d hx hd hs ⟨i,hi,h₃,hx'⟩).trans
    ((lower_boundary P g (by omega) hl L).trans (numerical_boundary P g (by omega) L hp).symm)

private theorem uniform (x : ℤ) (d : List ℤ) (hx : 3 ≤ x) (hd : Balanced x (x :: d))
    (hs : (x :: d).sum = 3 * (g : ℤ) - 3 + (x :: d).length)
    (ih : ∀ e : List ℤ, e.length < (x :: d).length → geometricPsi g e = P.psi g e)
    (higher : ∀ i > x, ∀ e : List ℤ, (i :: e).length = (x :: d).length →
      geometricPsi g (i :: e) = P.psi g (i :: e)) :
    geometricPsi g (x :: d) = P.psi g (x :: d) := by
  refine determine P g hg (x::d) (fun i hi => (hd i hi).1) hs ih ?_
  intro e he hlen hr ht hn
  have hb (i : ℤ) (hi : i ∈ e) : i ≤ x := by
    by_contra! hu
    have hp := List.perm_cons_erase hi
    exact hn (use_permutation P hp (higher i hu _ (hp.length_eq.symm.trans hlen)))
  obtain ⟨i,hi,hi'⟩ := find hx hd List.mem_cons_self he hlen hr ht
  have hix := le_antisymm (hb i hi) hi'
  subst i
  have hp := List.perm_cons_erase hi
  by_cases hbal : Balanced x e
  · exact unique hx hd hbal hlen hr ht
  have hd' : ∀ j ∈ e.erase x, 2 ≤ j ∧ j ≤ x := by
    intro j hj
    have hu := List.mem_of_mem_erase hj
    exact ⟨he j hu,hb j hu⟩
  have hs' : (x :: e.erase x).sum = 3 * (g : ℤ) - 3 + (x :: e.erase x).length := by
    rw [← hp.sum_eq,← hp.length_eq,hlen,ht,hs]
  have hn' : ¬ Balanced x (x :: e.erase x) :=
    fun b => hbal fun j hj => b j (hp.mem_iff.mp hj)
  exfalso
  apply hn
  apply use_permutation P hp
  refine regular P g hg hl h x _ (by omega) hd' hs' hn' ?_
  intro f hf
  exact higher (x+1) (by omega) f (by
    rw [List.length_cons,hf,← List.length_cons (a := x),← hp.length_eq,hlen])

theorem mixed_layer (d : List ℤ) : geometricPsi g d = P.psi g d := by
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
        have higher (i : ℤ) (hi : x < i) (f : List ℤ) (hf : (i :: f).length = n) :
            geometricPsi g (i :: f) = P.psi g (i :: f) :=
          hk (k-1) (by omega) _ _ hf (by omega)
        by_cases hb : ∃ i ∈ e, x < i
        · obtain ⟨i,hi,hix⟩ := hb
          have he := List.perm_cons_erase (List.mem_cons_of_mem x hi)
          exact use_permutation P he (higher i hix _ (he.length_eq.symm.trans hn))
        have hd : ∀ i ∈ e, 2 ≤ i ∧ i ≤ x := fun i hi =>
          ⟨hp i (List.mem_cons_of_mem x hi),le_of_not_gt fun h' => hb ⟨i,hi,h'⟩⟩
        by_cases ht : Balanced x (x :: e)
        · by_cases h₂ : x = 2
          · have hz := List.eq_replicate_of_mem
              (show ∀ i ∈ e, i = 2 from fun i hi => by have := hd i hi; omega)
            rw [hz]
            exact narrow_agree P g _ (narrow_twos x _ (.inl (by omega)))
          apply uniform P g hg hl h x e (by omega) ht hs
          · rwa [hn]
          rwa [hn]
        refine regular P g hg hl h _ _ hx hd hs ht ?_
        intro f hf
        exact higher (x+1) (by omega) f (by simp [hf,← hn])
    rintro (_|⟨x,e⟩) hn
    · apply reduce P geometricPsi_dilaton g [] (fun z hz => shorter z (by omega))
      intro _ hs _
      simp at hs
      omega
    exact aux ((N-x).toNat + 1) x e hn (by omega)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Slope
