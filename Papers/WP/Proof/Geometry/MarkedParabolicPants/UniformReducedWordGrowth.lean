import Papers.WP.Proof.Spectral.Funnel.PingPong.FreeParabolicRepresentation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Uniform properness starts with a true entry bound for every reduced
word of the moving normalized group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups

namespace WP.V5.Stage1.MarkedPantsFamilyProposal

open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelWordProof
open WP.V5.Spectral.FunnelPingPongProof

private def lead (p : Bool × Bool) (v : ℝ × ℝ) : ℝ := if p.1 then v.1 else v.2
private def minor (p : Bool × Bool) (v : ℝ × ℝ) : ℝ := if p.1 then v.2 else v.1
private def orientation (p : Bool × Bool) : ℝ := if p.1 then letterSign p.2 else -letterSign p.2

private theorem orientation_cases (p : Bool × Bool) : orientation p = 1 ∨ orientation p = -1 := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [orientation,letterSign]

private theorem orientation_sq (p : Bool × Bool) : orientation p ^ 2 = 1 := by
  rcases orientation_cases p with h | h <;> rw [h] <;> norm_num

private def column (A : SL(2,ℝ)) (j : Fin 2) : ℝ × ℝ := (A 0 j,A 1 j)

private theorem column_mul_lead (w : ℝ) (p : Bool × Bool) (A : SL(2,ℝ)) (j : Fin 2) :
    lead p (column (sourceLetter w p * A) j) =
      lead p (column A j) + orientation p * w * minor p (column A j) := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b
  all_goals
    simp only [sourceLetter,sourceGenerator,Bool.false_eq_true,↓reduceIte,
      parabolicB_zpow,parabolicA_zpow,lead,minor,column,orientation,letterSign,
      Matrix.SpecialLinearGroup.coe_mul,Int.cast_neg,Int.cast_one,one_mul,neg_one_mul]
  all_goals
    simp only [parabolicA,parabolicB,Matrix.mul_apply,Fin.sum_univ_two]
    norm_num
    try ring

private theorem column_mul_minor (w : ℝ) (p : Bool × Bool) (A : SL(2,ℝ)) (j : Fin 2) :
    minor p (column (sourceLetter w p * A) j) = minor p (column A j) := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b
  all_goals
    simp only [sourceLetter,sourceGenerator,Bool.false_eq_true,↓reduceIte,
      parabolicB_zpow,parabolicA_zpow,minor,column,
      Matrix.SpecialLinearGroup.coe_mul,Int.cast_neg,Int.cast_one,one_mul,neg_one_mul,
      parabolicA,parabolicB,Matrix.mul_apply,Fin.sum_univ_two]
    norm_num

private theorem opposite_lead_minor {p q : Bool × Bool} (hpq : p.1 ≠ q.1)
    (v : ℝ × ℝ) : lead p v = minor q v ∧ minor p v = lead q v := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  cases a <;> cases c <;> simp_all [lead,minor]

private theorem reduced_column_growth (w : ℝ) (hw : 2 ≤ w)
    (p : Bool × Bool) (l : List (Bool × Bool)) (hred : FreeGroup.IsReduced (p::l)) :
    ∃ (j : Fin 2) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      1 ≤ σ * minor p (column (sourceWord w (p::l)) j) ∧
      σ * minor p (column (sourceWord w (p::l)) j) + 1 ≤
        σ * orientation p * lead p (column (sourceWord w (p::l)) j) ∧
      w + (l.length : ℝ) * max 1 (w - 2) ≤
        σ * orientation p * lead p (column (sourceWord w (p::l)) j) := by
  induction l generalizing p with
  | nil =>
    let j : Fin 2 := if p.1 then 1 else 0
    have hMinor : minor p (column 1 j) = 1 := by
      cases hp : p.1 <;> norm_num [j,hp,minor,column,Matrix.SpecialLinearGroup.coe_one]
    have hLead : lead p (column 1 j) = 0 := by
      cases hp : p.1 <;> norm_num [j,hp,lead,column,Matrix.SpecialLinearGroup.coe_one]
    have hNil : sourceWord w [] = 1 := rfl
    have hM : minor p (column (sourceWord w [p]) j) = 1 := by
      rw [sourceWord_cons,column_mul_minor,hNil,hMinor]
    have hD : orientation p * lead p (column (sourceWord w [p]) j) = w := by
      rw [sourceWord_cons,column_mul_lead,hNil,hMinor,hLead]
      rcases orientation_cases p with h | h <;> rw [h] <;> ring
    refine ⟨j,1,Or.inl rfl,?_,?_,?_⟩
    · rw [hM,mul_one]
    · rw [hM,one_mul,one_mul,hD]
      linarith
    · rw [one_mul,hD]
      simp
  | cons q l ih =>
    have hR := FreeGroup.isReduced_cons_cons.mp hred
    obtain ⟨j,σ,hσ,hM,hMD,hL⟩ := ih q hR.2
    let A := sourceWord w (q::l)
    let M := σ * minor q (column A j)
    let D := σ * orientation q * lead q (column A j)
    change 1 ≤ M at hM
    change M + 1 ≤ D at hMD
    change w + (l.length : ℝ) * max 1 (w - 2) ≤ D at hL
    have hD : 1 ≤ D := by linarith only [hM,hMD]
    have hW : 0 ≤ w := by linarith only [hw]
    have hWD : D + (w - 2) ≤ (w - 1) * D := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hD)]
    have hWM : max 1 (w - 2) ≤ w*M := by
      have hh : w ≤ w * M := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hM hW
      exact max_le (by linarith only [hw,hh]) (by linarith only [hh])
    by_cases he : p.1 = q.1
    · have hpq : p = q := Prod.ext he (hR.1 he)
      subst p
      have hMinor : σ * minor q (column (sourceWord w (q::q::l)) j) = M := by
        rw [sourceWord_cons,column_mul_minor]
      have hLead : σ * orientation q * lead q (column (sourceWord w (q::q::l)) j) = D + w*M := by
        rw [sourceWord_cons,column_mul_lead]
        change σ * orientation q * (lead q (column A j) +
          orientation q * w * minor q (column A j)) = _
        dsimp only [D,M]
        rcases orientation_cases q with h | h <;> rw [h] <;> ring
      refine ⟨j,σ,hσ,?_,?_,?_⟩
      · exact hMinor.symm ▸ hM
      · rw [hMinor,hLead]
        linarith only [hMD,mul_nonneg hW (by linarith only [hM] : 0 ≤ M)]
      · rw [hLead,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        linarith only [hL,hWM]
    · let τ := σ * orientation q
      have hτ : τ = 1 ∨ τ = -1 := by
        rcases hσ with h | h <;> rcases orientation_cases q with k | k <;> norm_num [τ,h,k]
      have hFlip := opposite_lead_minor he (column A j)
      have hMinor : τ * minor p (column (sourceWord w (p::q::l)) j) = D := by
        rw [sourceWord_cons,column_mul_minor]
        change τ * minor p (column A j) = D
        rw [hFlip.2]
      have hLead : τ * orientation p * lead p (column (sourceWord w (p::q::l)) j) =
          orientation q * orientation p * M + w * D := by
        rw [sourceWord_cons,column_mul_lead]
        change τ * orientation p * (lead p (column A j) + orientation p * w * minor p (column A j)) = _
        rw [hFlip.1,hFlip.2]
        dsimp only [τ,M,D]
        rcases orientation_cases p with h | h <;> rw [h] <;> ring
      have hWorst : w * D - M ≤ orientation q * orientation p * M + w * D := by
        rcases orientation_cases p with h | h <;> rcases orientation_cases q with k | k <;>
          rw [h,k] <;> nlinarith only [hM]
      have hBound : (w - 1) * D ≤ w * D - M := by nlinarith only [hMD]
      have hGap : D + 1 ≤ w * D - M := by
        nlinarith only [hMD,mul_nonneg (sub_nonneg.mpr hw) (by linarith only [hD] : 0 ≤ D)]
      have hGrowth : D + max 1 (w - 2) ≤ orientation q * orientation p * M + w * D := by
        rcases le_total (1 : ℝ) (w - 2) with h | h
        · rw [max_eq_right h]
          exact (hWD.trans hBound).trans hWorst
        · rw [max_eq_left h]
          exact hGap.trans hWorst
      refine ⟨j,τ,hτ,hMinor.symm ▸ hD,?_,?_⟩
      · rw [hMinor,hLead]
        exact hGap.trans hWorst
      · rw [hLead,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        linarith only [hL,hGrowth]

private theorem signed_lead_le_of_bounded_entries (A : SL(2,ℝ)) (M : ℝ) (p : Bool × Bool)
    (j : Fin 2) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hM : ∀ i j, |A i j| ≤ M) :
    σ * orientation p * lead p (column A j) ≤ M := by
  have hAbs : |lead p (column A j)| ≤ M := by
    cases hp : p.1
    · simpa only [lead,hp,Bool.false_eq_true,↓reduceIte,column] using hM 1 j
    · simpa only [lead,hp,↓reduceIte,column] using hM 0 j
  rcases hσ with h | h <;> rcases orientation_cases p with k | k <;>
    rw [h,k] <;> nlinarith only [(abs_le.mp hAbs).1,(abs_le.mp hAbs).2]

private theorem reduced_word_bound (w M : ℝ) (hw : 2 ≤ w)
    (g : FreeGroup Bool) (hM : ∀ i j, |sourceHom w g i j| ≤ M)
    (p : Bool × Bool) (l : List (Bool × Bool)) (hg : g.toWord = p :: l) :
    w + (l.length : ℝ) * max 1 (w - 2) ≤ M := by
  have hRed : FreeGroup.IsReduced (p :: l) := by
    rw [← hg]
    exact FreeGroup.isReduced_toWord
  obtain ⟨j,σ,hσ,_,_,hL⟩ := reduced_column_growth w hw p l hRed
  rw [sourceHom_toWord w g,hg] at hM
  exact hL.trans (signed_lead_le_of_bounded_entries _ _ _ _ _ hσ hM)

private theorem normalized_pair_weighted_length_bounded (w M : ℝ) (hw : 2 ≤ w)
    (g : FreeGroup Bool) (hM : ∀ i j, |sourceHom w g i j| ≤ M) :
    (g.toWord.length : ℝ) * max 1 (w - 2) ≤ M := by
  cases hg : g.toWord with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul]
    exact (abs_nonneg _).trans (hM 0 0)
  | cons p l =>
    have hL := reduced_word_bound w M hw g hM p l hg
    have hWidth : max 1 (w - 2) ≤ w :=
      max_le (by linarith only [hw]) (by linarith)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith only [hL,hWidth]

/-- Bounded matrix entries bound reduced word length uniformly up to
and including the parabolic width. -/
theorem normalized_pair_word_length_bounded_at_endpoint (w M : ℝ) (hw : 2 ≤ w)
    (g : FreeGroup Bool) (hM : ∀ i j, |sourceHom w g i j| ≤ M) :
    (g.toWord.length : ℝ) ≤ M := by
  calc
    _ = (g.toWord.length : ℝ) * 1 := (mul_one _).symm
    _ ≤ (g.toWord.length : ℝ) * max 1 (w - 2) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
    _ ≤ M := normalized_pair_weighted_length_bounded w M hw g hM

/-- The marked word maps faithfully into the source matrix group at the
parabolic width as well as at positive waist. -/
theorem normalized_pair_sourceHom_injective_at_endpoint (w : ℝ) (hw : 2 ≤ w) :
    Function.Injective (sourceHom w) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hId
  cases hg : g.toWord with
  | nil => exact FreeGroup.toWord_eq_nil_iff.mp hg
  | cons p l =>
    have hM (i j : Fin 2) : |sourceHom w g i j| ≤ (1 : ℝ) := by
      rw [hId]
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.SpecialLinearGroup.coe_one]
    have hL := reduced_word_bound w 1 hw g hM p l hg
    have hWeight : 0 ≤ max 1 (w - 2) := zero_le_one.trans (le_max_left _ _)
    exfalso
    linarith only [hL,hw,mul_nonneg (Nat.cast_nonneg l.length) hWeight]

/-- For widths uniformly separated from 2, bounded actual matrix entries
force uniformly bounded reduced-word lengths. -/
theorem normalized_pair_word_length_bounded (a w M : ℝ) (ha : 2 < a) (hw : a ≤ w)
    (g : FreeGroup Bool) (hM : ∀ i j, |sourceHom w g i j| ≤ M) :
    (g.toWord.length : ℝ) * (a-2) ≤ M := by
  calc
    _ ≤ (g.toWord.length : ℝ) * max 1 (w-2) :=
      mul_le_mul_of_nonneg_left (le_trans (sub_le_sub_right hw 2) (le_max_right _ _))
        (Nat.cast_nonneg _)
    _ ≤ M := normalized_pair_weighted_length_bounded w M (ha.le.trans hw) g hM

#print axioms normalized_pair_word_length_bounded

end WP.V5.Stage1.MarkedPantsFamilyProposal
