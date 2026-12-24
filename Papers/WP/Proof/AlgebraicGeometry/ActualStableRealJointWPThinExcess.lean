import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinSize

/-! Mixed coefficients past the effective degree follow from shorter lists. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

variable {P} {g : ℕ}

theorem excess (hg : 3 ≤ g) (n : ℕ)
    (hs : ∀ e : List ℕ, e.length + 1 = n → Matches P g e)
    (d : List ℕ) (hd : d.length = n) (he : dimension g n < size d) :
    Matches P g d := by
  suffices ∀ k : ℕ, ∀ e : List ℕ, e.length = n → dimension g n < size e →
      dimension g n < e.sum + k → Matches P g e from
    this (dimension g n + 1) d hd he (by omega)
  intro k
  induction k with
  | zero =>
    intro e hl _ hm m h
    rw [hl] at h
    omega
  | succ k ih =>
    intro e hl hz hm
    by_cases h : ∃ i ∈ e, i < 3
    · obtain ⟨i,hi,ht⟩ := h
      let u := e.erase i
      have hp : e.Perm (i :: u) := List.perm_cons_erase hi
      have hu : u.length + 1 = n := hp.length_eq.symm.trans hl
      rw [size_perm hp,size_cons] at hz
      rw [hp.sum_eq,List.sum_cons] at hm
      have hv (j : ℕ) (hj : i < j) : Matches P g (j :: u) := by
        apply ih (j :: u) hu
        · rw [size_cons]
          omega
        rw [List.sum_cons]
        omega
      apply move_match hp
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
      · exact zero_of hg (fun j _ => hs _ (by rw [List.length_set,hu])) hv
      · exact one_of hg (hs u hu) hv
      exact two_of hg (hs u hu) hv
    push Not at h
    rw [size_eq e h] at hz
    intro m h'
    rw [hl] at h'
    omega

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
