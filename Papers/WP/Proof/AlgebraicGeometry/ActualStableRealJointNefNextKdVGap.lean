import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVProjected

/-! The actual connected two-point discrepancy has a bilinear second difference. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

def jetDB (P : PsiTheory) (g i v : ℕ) :=
  ∑ j ∈ Finset.range (g + 1), projectedD P j i * projectedB P (g - j) v

def jetCC (P : PsiTheory) (g i v : ℕ) :=
  ∑ j ∈ Finset.range g, projectedC P j i * projectedC P (g - 1 - j) v

theorem projected_G_second (P : PsiTheory) {g : ℕ} (hg : 1 ≤ g) (i v : ℕ)
    (hi : 1 ≤ i) (hv : 1 ≤ v) :
    24 * (G P g (i + 1) (v - 1) - 2 * G P g i v + G P g (i - 1) (v + 1)) =
      6 * jetCC P g i v - jetDB P g i v - jetDB P g v i := by
  have h := projected_pair_second P hg (i - 1) (v - 1)
  rw [jetDouble_CC, jetDouble_DB, jetDouble_DB,
    Nat.sub_add_cancel hi, Nat.sub_add_cancel hv, Nat.sub_add_cancel hg,
    show i - 1 + 2 = i + 1 by omega, show v - 1 + 2 = v + 1 by omega] at h
  unfold G jetCC jetDB
  rw [show i + 1 + (v - 1) = i + v by omega, show i - 1 + (v + 1) = i + v by omega,
    Nat.cast_sub hi, Nat.cast_sub hv]
  push_cast
  linear_combination h

theorem projectedB_excess (P : PsiTheory) {g i : ℕ} (hi : 3 * g < i) :
    projectedB P g i = 0 := by
  unfold projectedB F
  apply Finset.sum_eq_zero
  intro j _
  rw [rawJetB_excess P g (i - 1 + j) (by omega), mul_zero]

theorem projectedC_excess (P : PsiTheory) {g i : ℕ} (hi : 3 * g + 1 < i) :
    projectedC P g i = 0 := by
  unfold projectedC F
  apply Finset.sum_eq_zero
  intro j _
  rw [rawJetC_excess P g (i - 1 + j) (by omega), mul_zero]

theorem projectedD_excess (P : PsiTheory) {g i : ℕ} (hi : 3 * g ≤ i) :
    projectedD P g i = 0 := by
  unfold projectedD F
  apply Finset.sum_eq_zero
  intro j _
  rw [rawJetD_excess P g (i - 1 + j) (by omega), mul_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
