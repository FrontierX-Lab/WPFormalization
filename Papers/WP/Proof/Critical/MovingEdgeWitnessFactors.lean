import Papers.WP.Proof.Critical.CutCuspSeries

/-! The one- and two-old-label suppressions in the conditional cut
calculation preceding (K.11). The labels are specified, never reselected. -/
noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.MovingEdgeWitnessFactors

open WP.Critical Finset Filter
open scoped BigOperators Topology

/-- The planar leaf carries exactly q old end labels and must contain
every one of the given distinguished ends. -/
def labelledLeafChoices {N : ℕ} (F : Finset (Fin N)) (q : ℕ) : Finset (Finset (Fin N)) := by
  classical
  exact ((univ : Finset (Fin N)).powersetCard q).filter (fun A => F ⊆ A)

private theorem labelledLeafChoices_card {N q : ℕ} (F : Finset (Fin N))
    (hF : F.card ≤ q) : (labelledLeafChoices F q).card = (N-F.card).choose (q-F.card) := by
  classical
  have he : (labelledLeafChoices F q).card = ((Fᶜ).powersetCard (q-F.card)).card := by
    apply card_bij (fun A _ => A \ F)
    · intro A hA
      have h := mem_filter.mp hA
      refine mem_powersetCard.mpr ⟨?_,?_⟩
      · intro j hj
        exact Finset.mem_compl.mpr (mem_sdiff.mp hj).2
      · exact (card_sdiff_of_subset h.2).trans (congrArg (· - F.card) (mem_powersetCard.mp h.1).2)
    · intro A hA B hB heq
      exact (union_sdiff_of_subset (mem_filter.mp hA).2).symm.trans
        ((congrArg (F ∪ ·) heq).trans (union_sdiff_of_subset (mem_filter.mp hB).2))
    · intro A hA
      have ha := mem_powersetCard.mp hA
      have hdis : Disjoint F A := Finset.disjoint_left.mpr
        (fun j hjF hjA => (Finset.mem_compl.mp (ha.1 hjA)) hjF)
      refine ⟨F ∪ A,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,
        subset_union_left⟩,?_⟩
      · rw [card_union_of_disjoint hdis,ha.2]
        omega
      · apply Finset.ext
        intro j
        constructor
        · intro hj
          obtain ⟨hu,hFj⟩ := Finset.mem_sdiff.mp hj
          exact (Finset.mem_union.mp hu).resolve_left hFj
        · intro hj
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hj),
            Finset.mem_compl.mp (ha.1 hj)⟩
  rw [he,card_powersetCard,Finset.card_compl,Fintype.card_fin]

/-- Exact finite labelled allocation factor. In particular, one fixed label
costs q/N and two fixed distinct labels cost q(q-1)/(N(N-1)). -/
theorem labelledLeafChoices_exact {N q : ℕ} (F : Finset (Fin N)) (hF : F.card ≤ q) :
    ((labelledLeafChoices F q).card:ℝ) =
      (N.choose q:ℝ)*((q.descFactorial F.card:ℝ)/(N.descFactorial F.card:ℝ)) := by
  have hN : F.card ≤ N := by simpa using card_le_univ F
  have hD : (N.descFactorial F.card:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hN).ne'
  rw [labelledLeafChoices_card F hF,←mul_div_assoc]
  apply (eq_div_iff hD).mpr
  norm_cast
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
  have he := Nat.choose_mul (n := N) hF
  calc
    _ = F.card.factorial*((N.choose F.card)*((N-F.card).choose (q-F.card))) := by ring
    _ = _ := by rw [←he]; ring

/-- Multiplication of the q-th coefficient by the ordered falling
factorial selects distinguished old-end labels on the same leaf. -/
def pointedCutPhi01 (j : ℕ) : PowerSeries ℝ := PowerSeries.mk
  (fun q => (q.descFactorial j:ℝ)*PowerSeries.coeff q cutPhi01)

private lemma pointedCutPhi01_coeff_bounds {j q : ℕ} (hj : j=1 ∨ j=2) :
    0 ≤ PowerSeries.coeff q (pointedCutPhi01 j) ∧ PowerSeries.coeff q (pointedCutPhi01 j) ≤ 1 := by
  simp only [pointedCutPhi01,cutPhi01,PowerSeries.coeff_mk]
  by_cases h : 2 ≤ q
  · rw [ite_eq_left h]
    have hq : (2:ℝ) ≤ q := by exact_mod_cast h
    have hd : 0 < (q:ℝ)*((q:ℝ)-1) := mul_pos (by linarith) (by linarith)
    obtain rfl|rfl := hj
    · rw [Nat.descFactorial_one]
      refine ⟨by positivity,?_⟩
      rw [mul_one_div]
      exact (div_le_one₀ hd).mpr (by nlinarith)
    · have hf : (q.descFactorial 2:ℝ) = (q:ℝ)*((q:ℝ)-1) := by
        rw [Nat.descFactorial_succ,Nat.descFactorial_one,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ q)]
        simp [mul_comm]
      rw [hf,mul_one_div,div_self hd.ne']
      norm_num
  · rw [ite_eq_right h,mul_zero]
    norm_num

private lemma pointedCutPhi01_mass_bound (N j : ℕ) (z : ℝ)
    (hz : 0 ≤ z) (hz₂ : z ≤ 1/2) (hj : j=1 ∨ j=2) :
    cutCoefficientMass N (pointedCutPhi01 j) z ≤ 2*z^2 := by
  apply cutCoefficientMass_tail_le N 2 _ z hz hz₂
  · intro q hq
    simp [pointedCutPhi01,cutPhi01,show ¬ 2 ≤ q by omega]
  · intro q
    exact pointedCutPhi01_coeff_bounds hj

/-- The exact finite one- and two-old-label generating sums at z=N/h give
the claimed N/h and 1/h suppressions with absolute constants. -/
theorem marked_leaf_factor_bounds (N : ℕ) (h : ℝ) (hN : 2 ≤ N) (hh : 2*(N:ℝ) ≤ h) :
    let z := (N:ℝ)/h
    h*(cutCoefficientMass N (pointedCutPhi01 1) z/(N:ℝ)) ≤ 2*(N:ℝ)/h ∧
    h*(cutCoefficientMass N (pointedCutPhi01 2) z/((N:ℝ)*((N:ℝ)-1))) ≤ 4/h := by
  dsimp only
  let z := (N:ℝ)/h
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < h := by linarith
  have hNZ : 0 < (N:ℝ) := by linarith
  have hSub : 0 < (N:ℝ)-1 := by linarith
  have hz₀ : 0 ≤ z := by dsimp [z]; positivity
  have hz₂ : z ≤ 1/2 := (div_le_iff₀ hpos).mpr (by linarith)
  have hm₁ := pointedCutPhi01_mass_bound N 1 z hz₀ hz₂ (Or.inl rfl)
  have hm₂ := pointedCutPhi01_mass_bound N 2 z hz₀ hz₂ (Or.inr rfl)
  constructor
  · refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm₁ hNZ.le) hpos.le).trans_eq ?_
    dsimp [z]
    field_simp [hpos.ne',hNZ.ne']
  · refine (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hm₂ (mul_nonneg hNZ.le hSub.le)) hpos.le).trans ?_
    calc
      _ = 2*((N:ℝ)/((N:ℝ)-1))/h := by
        dsimp [z]
        field_simp [hpos.ne',hNZ.ne',hSub.ne']
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hpos.le
        have hb : (N:ℝ)/((N:ℝ)-1) ≤ 2 := (div_le_iff₀ hSub).mpr (by linarith)
        linarith

end WP.V5.Stage1.MovingEdgeWitnessFactors
