import Papers.WP.Proof.Spectral.Hecke.Definitions
import Papers.WP.Proof.Spectral.Funnel.Word.FunnelIntegerPowers

/-! Actual Hecke word matrices in the cone with boundary rays (1,1) and
(1,-1). In these coordinates all maps have positive entries for widths > 2. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

open Matrix
open scoped MatrixGroups

namespace WP.V5.Spectral.HeckePoincareProof
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelWordProof

abbrev HeckeDigit := Bool × ℕ

def HeckeDigit.value (d : HeckeDigit) : ℤ :=
  if d.1 then (d.2 : ℤ) + 1 else -((d.2 : ℤ) + 1)

def HeckeDigit.sign (d : HeckeDigit) : ℝ := if d.1 then 1 else -1

def coneBasis : Matrix (Fin 2) (Fin 2) ℝ := !![1,1;1,-1]

def coneBasisInv : Matrix (Fin 2) (Fin 2) ℝ := !![1/2,1/2;1/2,-1/2]

def coneDigit (w : ℝ) (d : HeckeDigit) : Matrix (Fin 2) (Fin 2) ℝ :=
  let a := ((d.2 : ℝ) + 1) * w
  if d.1 then !![a/2,(a+2)/2;(a-2)/2,a/2]
  else !![a/2,(a-2)/2;(a+2)/2,a/2]

def coneWord (w : ℝ) (xs : List HeckeDigit) : Matrix (Fin 2) (Fin 2) ℝ :=
  (xs.map (coneDigit w)).prod

def actualDigit (w : ℝ) (d : HeckeDigit) : SL(2,ℝ) :=
  parabolicA w ^ d.value * heckeInversion

def actualDigitWord (w : ℝ) (xs : List HeckeDigit) : SL(2,ℝ) :=
  (xs.map (actualDigit w)).prod

theorem coneBasis_inv_left : coneBasisInv * coneBasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coneBasisInv,coneBasis,Matrix.mul_apply,Fin.sum_univ_two]

theorem coneBasis_inv_right : coneBasis * coneBasisInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coneBasisInv,coneBasis,Matrix.mul_apply,Fin.sum_univ_two]

theorem coneDigit_eq (w : ℝ) (d : HeckeDigit) :
    coneDigit w d = d.sign • (coneBasisInv * (actualDigit w d).val * coneBasis) := by
  obtain ⟨ε,n⟩ := d
  rw [actualDigit,parabolicA_zpow, Matrix.SpecialLinearGroup.coe_mul]
  cases ε <;>
    ext i j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [coneDigit,HeckeDigit.sign,HeckeDigit.value,coneBasisInv,coneBasis,
      Matrix.mul_apply,Fin.sum_univ_two,parabolicA,heckeInversion] <;>
    ring

theorem coneWord_eq (w : ℝ) (xs : List HeckeDigit) :
    coneWord w xs = (xs.map HeckeDigit.sign).prod •
      (coneBasisInv * (actualDigitWord w xs).val * coneBasis) := by
  induction xs with
  | nil =>
    simp only [coneWord,actualDigitWord,List.map_nil,List.prod_nil,Matrix.SpecialLinearGroup.coe_one,
      mul_one,coneBasis_inv_left,one_smul]
  | cons d xs ih =>
    simp only [coneWord,actualDigitWord,List.map_cons,List.prod_cons,
      Matrix.SpecialLinearGroup.coe_mul] at *
    rw [coneDigit_eq,ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    congr 1
    calc
      _ = coneBasisInv * (actualDigit w d).val *
          (coneBasis * coneBasisInv) * ((xs.map (actualDigit w)).prod).val * coneBasis := by
        simp only [mul_assoc]
      _ = _ := by rw [coneBasis_inv_right,mul_one,mul_assoc coneBasisInv]

private def coneDigit_offset (d : HeckeDigit) (i j : Fin 2) : ℝ :=
  if i = j then 0 else if d.1 = (i == 0) then 2 else -2

private theorem coneDigit_offset_bounds (d : HeckeDigit) (i j : Fin 2) :
    -2 ≤ coneDigit_offset d i j ∧ coneDigit_offset d i j ≤ 2 := by
  unfold coneDigit_offset
  split
  · norm_num
  · split <;> norm_num

private theorem coneDigit_entry (w : ℝ) (d : HeckeDigit) (i j : Fin 2) :
    coneDigit w d i j = (((d.2 : ℝ) + 1) * w + coneDigit_offset d i j) / 2 := by
  rcases d with ⟨ε,n⟩
  cases ε <;> fin_cases i <;> fin_cases j <;>
    norm_num [coneDigit,coneDigit_offset,sub_eq_add_neg]

theorem coneDigit_nonneg {w : ℝ} (hw : 2 ≤ w) (d : HeckeDigit) (i j : Fin 2) :
    0 ≤ coneDigit w d i j := by
  have hcl := (coneDigit_offset_bounds d i j).1
  rw [coneDigit_entry]
  have h : w ≤ ((d.2 : ℝ) + 1) * w := by nlinarith only [hw,Nat.cast_nonneg (α := ℝ) d.2]
  linarith

theorem coneWord_nonneg {w : ℝ} (hw : 2 ≤ w) (xs : List HeckeDigit) (i j : Fin 2) :
    0 ≤ coneWord w xs i j := by
  induction xs generalizing i j with
  | nil =>
    change 0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    simp only [Matrix.one_apply]
    split <;> norm_num
  | cons d xs ih =>
    change 0 ≤ (coneDigit w d * coneWord w xs) i j
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (coneDigit_nonneg hw d i k) (ih k j))

private theorem coneAffine_le {a w v c : ℝ}
    (ha : 1 ≤ a) (hw : 2 ≤ w) (hwv : w ≤ v) (hc : c ≤ 2) :
    ((v+2)/(w+2)) * ((a*w+c)/2) ≤ (a*v+c)/2 := by
  have h₁ : 0 ≤ (v-w) * (2*a-c) := mul_nonneg (sub_nonneg.mpr hwv) (by linarith)
  have h₂ : (v+2) * ((a*w+c)/2) ≤ ((a*v+c)/2) * (w+2) := by
    nlinarith only [h₁]
  have hd : 0 < w+2 := by linarith
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hd).2 h₂

private theorem coneAffine_ge {a w v c : ℝ}
    (ha : 1 ≤ a) (hw : 2 < w) (hwv : w ≤ v) (hc : -2 ≤ c) :
    (a*v+c)/2 ≤ ((v-2)/(w-2)) * ((a*w+c)/2) := by
  have h₁ : 0 ≤ (v-w) * (2*a+c) := mul_nonneg (sub_nonneg.mpr hwv) (by linarith)
  have h₂ : ((a*v+c)/2) * (w-2) ≤ (v-2) * ((a*w+c)/2) := by
    nlinarith only [h₁]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (sub_pos.mpr hw)).2 h₂

private theorem coneDigit_le {w v : ℝ} (hw : 2 ≤ w) (hwv : w ≤ v)
    (d : HeckeDigit) (i j : Fin 2) :
    ((v+2)/(w+2)) * coneDigit w d i j ≤ coneDigit v d i j := by
  rw [coneDigit_entry,coneDigit_entry]
  exact coneAffine_le (le_add_of_nonneg_left (Nat.cast_nonneg _)) hw hwv (coneDigit_offset_bounds d i j).2

private theorem coneDigit_ge {w v : ℝ} (hw : 2 < w) (hwv : w ≤ v)
    (d : HeckeDigit) (i j : Fin 2) :
    coneDigit v d i j ≤ ((v-2)/(w-2)) * coneDigit w d i j := by
  rw [coneDigit_entry,coneDigit_entry]
  exact coneAffine_ge (le_add_of_nonneg_left (Nat.cast_nonneg _)) hw hwv (coneDigit_offset_bounds d i j).1

private theorem coneWord_comparison {w v α β : ℝ}
    (hw : 2 ≤ w) (hv : 2 ≤ v) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hl : ∀ d i j, α * coneDigit w d i j ≤ coneDigit v d i j)
    (hu : ∀ d i j, coneDigit v d i j ≤ β * coneDigit w d i j)
    (xs : List HeckeDigit) (i j : Fin 2) :
    α^xs.length * coneWord w xs i j ≤ coneWord v xs i j ∧
      coneWord v xs i j ≤ β^xs.length * coneWord w xs i j := by
  induction xs generalizing i j with
  | nil => simp [coneWord]
  | cons d xs ih =>
    have hLower (k : Fin 2) :
        (α * α ^ xs.length) * (coneDigit w d i k * coneWord w xs k j) ≤
          coneDigit v d i k * coneWord v xs k j := by
      rw [show ∀ a b c e : ℝ, (a*b)*(c*e)=(a*c)*(b*e) from fun _ _ _ _ => by ring]
      exact mul_le_mul (hl d i k) (ih k j).1
        (mul_nonneg (pow_nonneg hα _) (coneWord_nonneg hw xs k j)) (coneDigit_nonneg hv d i k)
    have hUpper (k : Fin 2) :
        coneDigit v d i k * coneWord v xs k j ≤
          (β * β ^ xs.length) * (coneDigit w d i k * coneWord w xs k j) := by
      rw [show ∀ a b c e : ℝ, (a*b)*(c*e)=(a*c)*(b*e) from fun _ _ _ _ => by ring]
      exact mul_le_mul (hu d i k) (ih k j).2 (coneWord_nonneg hv xs k j)
        (mul_nonneg hβ (coneDigit_nonneg hw d i k))
    change α^(xs.length+1) * (coneDigit w d * coneWord w xs) i j ≤
        (coneDigit v d * coneWord v xs) i j ∧
      (coneDigit v d * coneWord v xs) i j ≤ β^(xs.length+1) * (coneDigit w d * coneWord w xs) i j
    simp only [Matrix.mul_apply, pow_succ', Finset.mul_sum]
    exact ⟨Finset.sum_le_sum (fun k _ => hLower k),Finset.sum_le_sum (fun k _ => hUpper k)⟩

theorem coneWord_width_comparison {w v : ℝ}
    (hw : 2 < w) (hwv : w ≤ v) (xs : List HeckeDigit) (i j : Fin 2) :
    ((v+2)/(w+2))^xs.length * coneWord w xs i j ≤ coneWord v xs i j ∧
      coneWord v xs i j ≤ ((v-2)/(w-2))^xs.length * coneWord w xs i j := by
  exact coneWord_comparison hw.le (hw.le.trans hwv) (div_nonneg (by linarith) (by linarith))
    (div_nonneg (by linarith) (by linarith)) (coneDigit_le hw.le hwv) (coneDigit_ge hw hwv) xs i j

#print axioms coneWord_eq
#print axioms coneWord_width_comparison

end WP.V5.Spectral.HeckePoincareProof
