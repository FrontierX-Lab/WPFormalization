import Papers.WP.Proof.Local.SourceRootFunctional.HuangPatternGenusFibers
import Papers.WP.Proof.Local.SourceRootFunctional.SublinearFixedCarrier
import Papers.WP.Proof.Spectral.Huang.Sublinear.CarrierPatternCount
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangBoundaryObjects

/-! The numerical and actual-edge boundary tail of Lemma S.1. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral

open WP WP.External Finset
open WP.V5.RootFunctional

universe u v

private theorem carrier_sublinear_large {C : ℝ} (hC : 1 ≤ C)
    {g n h a k r : ℕ} (hm : 1 ≤ carrierComplexity h a k) (hr : 1 ≤ r)
    (hg : C * ((n + (r + carrierComplexity h a k) ^ 2 : ℕ) : ℝ) ≤ g) :
    h + k ≤ g := by
  let m := carrierComplexity h a k
  let t := r + m
  have ht : 2 ≤ t := by dsimp [t, m]; omega
  have hhk : h + k ≤ m + 2 := by unfold m carrierComplexity; omega
  have ht2 : 2 * t ≤ t ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right t ht
  have hCmul : ((n + t ^ 2 : ℕ) : ℝ) ≤ C * ((n + t ^ 2 : ℕ) : ℝ) := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) (n + t ^ 2)))
  have hg' : n + t ^ 2 ≤ g := by exact_mod_cast hCmul.trans hg
  dsimp only [t] at *
  omega

/-- The literal Huang pattern tail has the original fixed-pattern bound
of Appendix S. The genus regrouping preserves all multiplicities and
the original deficit cutoff. -/
theorem sublinear_pattern_tail :
    ∃ (C : ℝ) (n₀ A : ℕ), 4 ≤ C ∧ 2 ≤ n₀ ∧ 1 ≤ A ∧
      ∀ (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
        (g n h a k R : ℕ) (p : CarrierPattern k),
        let m := carrierComplexity h a k
        let t := (R + 1) + m
        1 ≤ m → n₀ ≤ n → C * ((n + t ^ 2 : ℕ) : ℝ) ≤ g →
        patternTail G p g n h a R ≤
          (((A * t : ℕ) : ℝ) ^ (A * t)) * ((n : ℝ) ^ (R + 2) / (g : ℝ) ^ (R + 1)) := by
  obtain ⟨C, n₀, A, hC, hn₀, hA, hPattern⟩ := sublinear_fixed_pattern_bound
  refine ⟨C, n₀, A, hC, hn₀, hA, ?_⟩
  intro P G g n h a k R p
  dsimp only
  intro hm hn hg
  have hlarge := carrier_sublinear_large (by linarith : 1 ≤ C) hm
    (Nat.succ_le_succ (Nat.zero_le R)) hg
  obtain ⟨s, degree, data, hb, hGenus, hDegree, hCommon, hTail, _⟩ :=
    huang_pattern_genus_fibers p g n h a hlarge hm
  rw [hTail P G R]
  exact hPattern g n h a k p.pairs.card p.blocks.card (R + 1) s degree data hb P G
    (by omega) hm hn hg hGenus hDegree hCommon

/-- The original unfiltered Huang pattern sum has the scale (S.12).
This statement uses the literal labeled WP weights. -/
theorem sublinear_pattern_weight_unfiltered :
    ∃ (C : ℝ) (n₀ A : ℕ), 4 ≤ C ∧ 2 ≤ n₀ ∧ 1 ≤ A ∧
      ∀ (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
        (g n h a k : ℕ) (p : CarrierPattern k),
        let m := carrierComplexity h a k
        let Cₘ := ((A * (m + m) : ℕ) : ℝ) ^ (A * (m + m))
        1 ≤ m → n₀ ≤ n → C * ((n + (m + m) ^ 2 : ℕ) : ℝ) ≤ g →
        (∑ q : ComplementaryAllocation p g n h a, q.labeledWeight G) ≤
          Cₘ * (((n : ℝ) ^ 2 / g) * ((n : ℝ) / g) ^ (m - 1)) := by
  obtain ⟨C, n₀, A, hC, hn₀, hA, hWhole⟩ := sublinear_fixed_carrier_pattern_bound
  refine ⟨C, n₀, A, hC, hn₀, hA, ?_⟩
  intro P G g n h a k p
  dsimp only
  intro hm hn hg
  have hlarge := carrier_sublinear_large (by linarith : 1 ≤ C) hm hm hg
  obtain ⟨s, degree, data, hb, hGenus, hDegree, hCommon, _, hFull⟩ :=
    huang_pattern_genus_fibers p g n h a hlarge hm
  rw [hFull P G]
  exact hWhole g n h a k p.pairs.card p.blocks.card s degree data hb P G hm hn hg
    hGenus hDegree hCommon

private theorem sublinear_card_grade (A C k t : ℕ) (hC : A + 4 ≤ C) (ht : 2 ≤ t)
    (hk : k ≤ t + 1) :
    (Fintype.card (CarrierPattern k) : ℝ) * ((↑(A * t : ℕ) : ℝ) ^ (A * t)) ≤
      (↑(C * t : ℕ) : ℝ) ^ (C * t) := by
  let Z := (↑(C * t : ℕ) : ℝ)
  have hkb : k + 1 ≤ C * t := calc
    _ ≤ 4 * t := by omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hZ : 1 ≤ Z := by
    dsimp only [Z]
    exact_mod_cast (show 1 ≤ C * t from Nat.mul_pos (by omega) (by omega))
  have hc : (Fintype.card (CarrierPattern k) : ℝ) ≤ ((k : ℝ) + 1) ^ (2 * k) := by
    exact_mod_cast sublinear_carrier_pattern_count k
  have hbase : ((k : ℝ) + 1) ≤ Z := by
    dsimp only [Z]
    exact_mod_cast hkb
  have hAt : (↑(A * t : ℕ) : ℝ) ≤ Z := by
    dsimp only [Z]
    exact_mod_cast Nat.mul_le_mul_right t (show A ≤ C by omega)
  have he : 2 * k + A * t ≤ C * t := calc
    _ ≤ 4 * t + A * t := by omega
    _ = (A + 4) * t := by ring
    _ ≤ _ := Nat.mul_le_mul_right t hC
  calc
    _ ≤ Z ^ (2 * k) * Z ^ (A * t) :=
      mul_le_mul (hc.trans (pow_le_pow_left₀ (by positivity) hbase _))
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hAt _) (by positivity) (by positivity)
    _ = Z ^ (2 * k + A * t) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hZ he

/-- The original (S.1) sum over all valid gluing patterns, and the
boundary kernel with its actual-edge Jacobian. A natural absolute
constant can be used simultaneously in the genus threshold and grade. -/
theorem sublinear_complementary_carrier_tail :
    ∃ C n₀ : ℕ, 4 ≤ C ∧ 2 ≤ n₀ ∧
      ∀ (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (g n h a k R : ℕ),
        let m := carrierComplexity h a k
        let t := R + 1 + m
        let bound := (((C * t : ℕ) : ℝ) ^ (C * t)) *
          (((n : ℝ) + 1) ^ (R + 2) / (g : ℝ) ^ (R + 1))
        1 ≤ m → n₀ ≤ n → C * (n + t ^ 2) ≤ g →
        complementaryVolumeTail G g n h a k R ≤ bound ∧
          ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
            complementaryBoundaryTail G g n h a k R x ≤
              ((1 + ∑ i, x i) ^ k * Real.exp (∑ i, x i)) * bound := by
  obtain ⟨C₀, n₀, A, _, hn₀, _, hPattern⟩ := sublinear_pattern_tail
  obtain ⟨J, hJ⟩ := exists_nat_ge C₀
  let C := J + A + 4
  refine ⟨C, n₀, by dsimp [C]; omega, hn₀, ?_⟩
  intro P G g n h a k R
  dsimp only
  intro hm hn hg
  let m := carrierComplexity h a k
  let t := R + 1 + m
  let small := (n : ℝ) ^ (R + 2) / (g : ℝ) ^ (R + 1)
  let large := ((n : ℝ) + 1) ^ (R + 2) / (g : ℝ) ^ (R + 1)
  let grade := ((↑(C * t : ℕ) : ℝ) ^ (C * t))
  have hC₀ : C₀ ≤ C := hJ.trans (by
    exact_mod_cast (show J ≤ C by dsimp [C]; omega))
  have hgr : C₀ * ((n + t ^ 2 : ℕ) : ℝ) ≤ g := by
    exact (mul_le_mul_of_nonneg_right hC₀ (Nat.cast_nonneg _)).trans (by exact_mod_cast hg)
  have ht : 2 ≤ t := by dsimp [t, m]; omega
  have hkt : k ≤ t + 1 := by dsimp [t, m, carrierComplexity]; omega
  have hsmall : 0 ≤ small := by dsimp [small]; positivity
  have hsmall_le : small ≤ large := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hGrade : 0 ≤ grade := by dsimp [grade]; positivity
  have hVol : complementaryVolumeTail G g n h a k R ≤ grade * large := by
    unfold complementaryVolumeTail
    calc
      _ ≤ ∑ _p : CarrierPattern k, (↑(A * t : ℕ) : ℝ) ^ (A * t) * small :=
        sum_le_sum fun p _ => hPattern P G g n h a k R p hm hn hgr
      _ = ((Fintype.card (CarrierPattern k) : ℝ) * (↑(A * t : ℕ) : ℝ) ^ (A * t)) * small := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
      _ ≤ grade * small := mul_le_mul_of_nonneg_right
        (sublinear_card_grade A C k t (by dsimp [C]; omega) ht hkt) hsmall
      _ ≤ grade * large := mul_le_mul_of_nonneg_left hsmall_le hGrade
  refine ⟨hVol, ?_⟩
  intro x hx
  change complementaryBoundaryTail G g n h a k R x ≤
    ((1 + ∑ i, x i) ^ k * Real.exp (∑ i, x i)) * (grade * large)
  by_cases hk : 1 ≤ k
  · have hs : 3 ≤ 2 * h + a + k := by unfold carrierComplexity at hm; omega
    exact (complementaryBoundaryTail_upper G g n h a k R x hk hs hx).trans
      (mul_le_mul_of_nonneg_left hVol (by
        have hSum := sum_nonneg (s := univ) (fun i _ => hx i)
        positivity))
  · have emptyPatterns : IsEmpty (CarrierPattern k) := ⟨fun p => by
      obtain ⟨B, hB⟩ := p.blocks_nonempty
      obtain ⟨i, _⟩ := p.block_nonempty ⟨B, hB⟩
      have hi := i.isLt
      omega⟩
    let _ := emptyPatterns
    simp only [complementaryBoundaryTail, sum_of_isEmpty]
    have hSum := sum_nonneg (s := univ) (fun i _ => hx i)
    have hLarge : 0 ≤ large := hsmall.trans hsmall_le
    positivity

end WP.V5.Spectral
