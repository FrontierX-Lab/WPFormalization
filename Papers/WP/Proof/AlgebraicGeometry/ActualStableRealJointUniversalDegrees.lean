import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicActual

/-! Stability of the selected degree lists under string, dilaton and gluing. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open Descendant

private def above (m : ℤ) (d : List ℤ) : ℕ :=
  (d.map fun i => if m ≤ i then (1 : ℕ) else 0).sum

private theorem above_cons (m x : ℤ) (d : List ℤ) :
    above m (x :: d) = (if m ≤ x then 1 else 0) + above m d := by
  simp [above]

private theorem above_lower (m : ℤ) (d : List ℤ) (i : ℕ) :
    above m (d.set i (d[i]! - 1)) ≤ above m d := by
  induction d generalizing i with
  | nil => simp
  | cons x d ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.getElem!_cons_zero, above_cons]
      split_ifs <;> omega
    | succ j =>
      rw [List.getElem!_cons_succ, List.set_cons_succ, above_cons, above_cons]
      exact Nat.add_le_add_left (ih j) _

private theorem above_perm {d e : List ℤ} (h : d.Perm e) (m : ℤ) :
    above m d = above m e :=
  (h.map fun i => if m ≤ i then (1 : ℕ) else 0).sum_eq

private theorem above_replicate (m x : ℤ) (n : ℕ) :
    above m (List.replicate n x) = n * (if m ≤ x then 1 else 0) := by
  simp [above]

private theorem above_pos {x : ℤ} {d : List ℤ} (hx : x ∈ d)
    {m : ℤ} (h : m ≤ x) : 0 < above m d := by
  rw [above_perm (List.perm_cons_erase hx), above_cons, ite_eq_left h]
  omega

/-- Degree lists with at most one exponent larger than two. An exponent above four
is allowed only when at most two exponents reach two. -/
def Narrow (d : List ℤ) : Prop :=
  above 3 d ≤ 1 ∧ (above 5 d = 0 ∨ above 2 d ≤ 2)

private theorem shrink {d e : List ℤ} (hd : Narrow d)
    (hl : ∀ m : ℤ, above m e ≤ above m d) : Narrow e := by
  have := hl 3
  have := hl 5
  have := hl 2
  unfold Narrow at *
  omega

theorem Narrow.perm {d e : List ℤ} (hd : Narrow d) (h : d.Perm e) : Narrow e :=
  shrink hd fun m => (above_perm h m).ge

theorem Narrow.zeros {d : List ℤ} (hd : Narrow d) (n : ℕ) :
    Narrow (List.replicate n 0 ++ d) := by
  have ha (m : ℤ) (h : 0 < m) : above m (List.replicate n 0 ++ d) = above m d := by
    simp [above,not_le.mpr h]
  rwa [Narrow, ha _ (by decide), ha _ (by decide), ha _ (by decide)]

theorem Narrow.select {d : List ℤ} (hd : Narrow d) (I : Finset ℕ) :
    Narrow (WP.selected d I) := by
  refine shrink hd fun m => ?_
  rw [← above_perm (WP.selected_partition_perm d I)]
  simp [above]

private theorem Narrow.tail {d : List ℤ} {i : ℤ} (hd : Narrow (i :: d)) : Narrow d :=
  shrink hd fun m => by rw [above_cons]; omega

private theorem Narrow.normal {d : List ℤ} (hd : Narrow d) (hne : d ≠ [])
    (hp : ∀ i ∈ d, 2 ≤ i) :
    ∃ (m : ℤ) (n : ℕ), d.Perm (m :: List.replicate n 2) ∧ 2 ≤ m ∧ (m ≤ 4 ∨ n ≤ 1) := by
  obtain ⟨x,hx,hu⟩ : ∃ x ∈ d, (∀ i ∈ d, i ≤ 2) ∨ 3 ≤ x := by
    by_cases h : ∀ i ∈ d, i ≤ 2
    · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hne
      exact ⟨x,hx,.inl h⟩
    push Not at h
    obtain ⟨x,hx,ht⟩ := h
    exact ⟨x,hx,.inr (by omega)⟩
  have he := List.perm_cons_erase hx
  have hh := hd.perm he
  have ht : ∀ y ∈ d.erase x, y = 2 := by
    intro y hy
    have hmem := List.mem_of_mem_erase hy
    have hlo := hp y hmem
    rcases hu with h|h
    · exact le_antisymm (h y hmem) hlo
    have hb := hh.1
    rw [above_cons, ite_eq_left h] at hb
    by_contra he'
    have := above_pos hy (show 3 ≤ y by omega)
    omega
  refine ⟨x,(d.erase x).length,he.trans (List.Perm.cons x
    (List.Perm.of_eq (List.eq_replicate_of_mem ht))),hp x hx,?_⟩
  have hm := hp x hx
  have hb := hh.2
  rw [List.eq_replicate_of_mem ht, above_cons, above_cons, above_replicate,
    above_replicate, ite_eq_left hm] at hb
  by_cases hx4 : x ≤ 4
  · exact .inl hx4
  have hx5 : 5 ≤ x := by omega
  simp [hx5] at hb
  omega

variable (P : PsiTheory)

theorem narrow_induction (g : ℕ) (hg : 3 ≤ g)
    (hp : ∀ (m : ℤ) (n : ℕ), 2 ≤ m → (m ≤ 4 ∨ n ≤ 1) →
      m + n = 3 * (g : ℤ) - 2 →
      geometricPsi g (m :: List.replicate n 2) = P.psi g (m :: List.replicate n 2))
    (d : List ℤ) (h : Narrow d) : geometricPsi g d = P.psi g d := by
  induction d using (measure List.length).wf.induction with
  | h d ih =>
    by_cases hv : (∃ i ∈ d, i < 0) ∨ d.sum ≠ 3 * (g : ℤ) - 3 + d.length
    · exact (geometricPsi_vanish _ _ (.inr hv)).trans (P.vanish _ _ (.inr hv)).symm
    push Not at hv
    obtain ⟨hn,hd⟩ := hv
    by_cases hz : 0 ∈ d
    · let e := d.erase 0
      have he : d.Perm (0 :: e) := List.perm_cons_erase hz
      apply use_permutation P he
      have st : WP.Stable g e.length := by unfold WP.Stable; omega
      rw [geometricPsi_string g e st,P.string g e st]
      refine Finset.sum_congr rfl fun i _ => ih _ ?_ ?_
      · change (e.set i (e[i]! - 1)).length < d.length
        rw [List.length_set,he.length_eq,List.length_cons]
        omega
      exact shrink (h.perm he).tail fun m => above_lower m e i
    by_cases ho : 1 ∈ d
    · let e := d.erase 1
      have he : d.Perm (1 :: e) := List.perm_cons_erase ho
      apply use_permutation P he
      have st : WP.Stable g e.length := by unfold WP.Stable; omega
      rw [geometricPsi_dilaton g e st,P.dilaton g e st,ih e _ (h.perm he).tail]
      change e.length < d.length
      rw [he.length_eq,List.length_cons]
      omega
    have hd' : d ≠ [] := by rintro rfl; simp at hd; omega
    obtain ⟨m,n,he,hm,hb⟩ := h.normal hd' (by
      intro i hi
      have h₀ : i ≠ 0 := fun hh => hz (hh ▸ hi)
      have h₁ : i ≠ 1 := fun hh => ho (hh ▸ hi)
      have := hn i hi
      omega)
    rw [he.sum_eq,he.length_eq,List.sum_cons,List.sum_replicate,List.length_cons,
      List.length_replicate,nsmul_eq_mul] at hd
    exact use_permutation P he (hp m n hm hb (by omega))

theorem narrow_twos (k : ℤ) (n : ℕ) (h : k ≤ 4 ∨ n ≤ 1) :
    Narrow (k :: List.replicate n 2) := by
  simp only [Narrow,above_cons,above_replicate]
  split_ifs <;> simp_all <;> omega

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end
