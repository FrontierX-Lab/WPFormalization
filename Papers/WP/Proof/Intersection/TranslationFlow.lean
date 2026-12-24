import Papers.WP.Proof.Intersection.TranslationDensity

noncomputable section
open MvPolynomial
namespace WP.Analysis.DifferentialPolynomials

/-- Translation of the potential lowers the time index of each KdV vector field. -/
theorem translation_kdv_commutator (k : ℕ) :
    ⁅evolution 1, kdvEvolution (k+1)⁆ = kdvEvolution k := by
  simp only [kdvEvolution, evolution_commutator, Derivation.map_one_eq_zero, sub_zero]
  rw [← dx_evolution_commute, lenardDensity_translation]

def loweredFlow : ℕ → Derivation ℚ Jet Jet
  | 0 => 0
  | k+1 => kdvEvolution k

theorem translation_kdv_apply (k : ℕ) (p : Jet) :
    evolution 1 (kdvEvolution k p) =
      kdvEvolution k (evolution 1 p) + loweredFlow k p := by
  cases k with
  | zero =>
    simp only [kdvEvolution_zero, loweredFlow, Derivation.zero_apply, add_zero]
    exact (dx_evolution_commute 1 p).symm
  | succ k =>
    have h := congrArg (fun D : Derivation ℚ Jet Jet => D p) (translation_kdv_commutator k)
    simp only [Derivation.commutator_apply] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

theorem loweredFlow_commute (k l : ℕ) :
    Function.Commute (loweredFlow k : Jet → Jet) (kdvEvolution l) := by
  cases k with
  | zero => intro p; simp [loweredFlow]
  | succ k => exact kdvEvolution_commute k l

def iteratedMultiset (L : Multiset ℕ) (p : Jet) : Jet := iteratedFlows L.toFinsupp p

@[simp] theorem iteratedMultiset_zero (p : Jet) : iteratedMultiset 0 p = p := by
  simp [iteratedMultiset]

@[simp] theorem iteratedMultiset_cons (L : Multiset ℕ) (k : ℕ) (p : Jet) :
    iteratedMultiset (k ::ₘ L) p = kdvEvolution k (iteratedMultiset L p) := by
  simp only [iteratedMultiset, ← Multiset.singleton_add, Multiset.toFinsupp_add,
    Multiset.toFinsupp_singleton]
  rw [add_comm, iteratedFlows_add_single]

theorem iteratedMultiset_loweredFlow (L : Multiset ℕ) (k : ℕ) (p : Jet) :
    loweredFlow k (iteratedMultiset L p) = iteratedMultiset L (loweredFlow k p) := by
  induction L using Multiset.induction_on with
  | empty => rfl
  | cons l L ih =>
    rw [iteratedMultiset_cons, (loweredFlow_commute k l) _, ih, iteratedMultiset_cons]

/-- The translation commutator with an arbitrary unordered product of flows. -/
theorem translation_iteratedMultiset (L : Multiset ℕ) (p : Jet) :
    evolution 1 (iteratedMultiset L p) = iteratedMultiset L (evolution 1 p) +
      (L.map (fun k => iteratedMultiset (L.erase k) (loweredFlow k p))).sum := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons l L ih =>
    rw [iteratedMultiset_cons, translation_kdv_apply, ih, map_add,
      iteratedMultiset_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head,
      iteratedMultiset_loweredFlow]
    have hh : kdvEvolution l
        ((L.map (fun k => iteratedMultiset (L.erase k) (loweredFlow k p))).sum) =
        (L.map (fun k => iteratedMultiset ((l ::ₘ L).erase k) (loweredFlow k p))).sum := by
      rw [map_multiset_sum, Multiset.map_map]
      apply congrArg Multiset.sum
      apply Multiset.map_congr rfl
      intro k hk
      change kdvEvolution l (iteratedMultiset (L.erase k) (loweredFlow k p)) = _
      rw [← iteratedMultiset_cons]
      congr 1
      by_cases hkl : k = l
      · subst k
        simp [Multiset.cons_erase hk]
      · simp [Multiset.erase_cons_tail, Ne.symm hkl]
    rw [hh]
    abel

theorem iterate_dx_one_succ (i : ℕ) : (dx : Jet → Jet)^[i+1] 1 = 0 := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih, map_zero]

/-- On the spatial initial jet `u=x`, spatial differentiation equals translation
of the potential after evaluation. -/
theorem eval_initial_dx_eq_translation (p : Jet) :
    eval topologicalInitialJet (dx p) = eval topologicalInitialJet (evolution 1 p) := by
  have hX (i : ℕ) : eval topologicalInitialJet (dx (X i)) =
      eval topologicalInitialJet (evolution 1 (X i)) := by
    cases i with
    | zero => simp [topologicalInitialJet]
    | succ i => simp [topologicalInitialJet, iterate_dx_one_succ]
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.derivation_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    rw [hp, hX]

end WP.Analysis.DifferentialPolynomials
