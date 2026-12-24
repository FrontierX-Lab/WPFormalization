import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerRecurrence

/-! Removing one full family of gluing tests and recovering the first genus-four test. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Tower

open Descendant WP.Analysis.DifferentialPolynomials

/-- Only the original tests with tail different from [2,2]. -/
def Trimmed : Prop :=
  ∀ (g : ℕ) (m : ℤ) (d : List ℤ), 5 ≤ g → 2 ≤ m → (∀ i ∈ d, 2 ≤ i ∧ i ≤ m) →
    (m :: d).sum = 3 * (g : ℤ) - 3 + (m :: d).length →
    ((∃ i ∈ d, 3 ≤ i) ∨ (4 ≤ m ∧ 2 ≤ d.length)) → d ≠ [2, 2] →
    let L := (m + 1) :: d
    (2 * (g : ℝ) + L.length - 1) * geometricPsi g (0 :: L) =
      boundary geometricPsi g L

theorem trimmed_of_five (h : Quartic.FromFive) : Trimmed :=
  fun g m d hg hm hd hs hr _ => h g m d hg hm hd hs hr

theorem first (h : Trimmed) (g : ℕ) (hg : 5 ≤ g) : test g [3] := by
  have he := h g (3 * (g : ℤ) - 4) [3] hg (by omega) (by simp; omega)
    (by simp; omega) (.inl ⟨3,by simp,le_rfl⟩) (by decide)
  rw [show 3 * (g : ℤ) - 4 + 1 = 3 * (g : ℤ) - 3 by omega] at he
  exact he

theorem second (h : Quartic.FromFive) (g : ℕ) (hg : 5 ≤ g) : test g [2, 2] := by
  have he := h g (3 * (g : ℤ) - 4) [2,2] hg (by omega) (by simp; omega)
    (by simp) (.inr ⟨by omega,by decide⟩)
  rw [show 3 * (g : ℤ) - 4 + 1 = 3 * (g : ℤ) - 3 by omega] at he
  exact he

theorem propagate (h : Trimmed) (hz : gap 4 = 0) (g : ℕ) (hg : 4 ≤ g) :
    gap g = 0 := by
  induction g, hg using Nat.le_induction with
  | base => exact hz
  | succ g hg ih =>
    have e := (recurrence (g+1) (by omega)).1.mp (first h _ (by omega))
    rw [Nat.add_sub_cancel,ih,zero_div] at e
    exact (mul_eq_zero.mp e).resolve_left (by positivity)

theorem from_five_iff : Quartic.FromFive ↔ Trimmed ∧ gap 4 = 0 := by
  constructor
  · intro h
    have ht := trimmed_of_five h
    exact ⟨ht,(consecutive 5 le_rfl (first ht 5 le_rfl) (second h 5 le_rfl)).2⟩
  rintro ⟨h,hz⟩ g m d hg hm hd hs hr
  by_cases he : d = [2,2]
  · subst d
    simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,Nat.cast_add,
      Nat.cast_one,Nat.cast_zero] at hs
    rw [show m + 1 = 3 * (g : ℤ) - 3 by omega]
    apply (recurrence g hg).2.mpr
    rw [propagate h hz g (by omega),propagate h hz (g-1) (by omega),mul_zero,zero_div]
  exact h g m d hg hm hd hs hr he

theorem higher_iff_trimmed : Cutting.HigherBoundary ↔
    Quartic.Nine ∧ Quartic.test 8 [2,2] ∧ Trimmed := by
  rw [Quartic.higher_iff_ten,from_five_iff]
  refine ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,?_⟩
  rintro ⟨hn,hb,ht⟩
  have e := base.1.mp hn.1
  have f := base.2.mp hb
  exact ⟨hn,hb,ht,by linarith only [e,f]⟩

theorem first_iff_pivot (h : Quartic.FromFive) :
    Quartic.test 8 [3] ↔ Cubic.FourFour := by
  have hz := (from_five_iff.mp h).2
  let P := topologicalPsiTheory
  rw [base.1,hz,← Cubic.agreement_iff_pivot P,Cubic.agreement_iff_pair]
  unfold defect
  constructor <;> intro he <;> linarith only [he]

def Eight : Prop :=
  Quartic.test 7 [4] ∧ Quartic.test 7 [3,2] ∧ Quartic.test 6 [4,2] ∧
  Quartic.test 6 [3,3] ∧ Quartic.test 6 [3,2,2] ∧ Quartic.test 5 [4,3] ∧
  Quartic.test 5 [3,3,2] ∧ Quartic.test 5 [3,2,2,2]

theorem higher_iff_eight : Cutting.HigherBoundary ↔
    Cubic.FourFour ∧ Eight ∧ Quartic.FromFive := by
  rw [Quartic.higher_iff]
  refine ⟨fun h => ⟨h.1,h.2.1.2,h.2.2⟩,?_⟩
  rintro ⟨hp,he,hf⟩
  exact ⟨hp,⟨(first_iff_pivot hf).mpr hp,he⟩,hf⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Tower
