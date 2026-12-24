import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDeepBalance

/-! Count endpoints under an altitude ceiling. A terminal condition
can test the subtree beginning at the reached vertex. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def childGap (g : ℤ) (i : Fin 3) : ℤ := max 0 (offspring g i)

open _root_.Classical in
def tally (U : ℤ) (P : Forest → Prop) : Forest → ℤ → ℤ → ℕ
  | .nil, x, _ => if x = 0 ∧ P .nil then 1 else 0
  | .node i l r, x, g =>
    if 0 < x ∧ x < U then tally U P l (offspring x i) (childGap g i) +
      if openChild x g i l then tally U P r x g else 0
    else if x = 0 ∧ P (.node i l r) then 1 else 0

def loadAt (U : ℤ) (P : Forest → Prop) (n : ℕ) (x g : ℤ) : ℝ :=
  ∑ t ∈ trees n, treeWeight t * tally U P t x g

variable {U : ℤ} {P : Forest → Prop} {x g : ℤ}

theorem loadAt_nonneg (U : ℤ) (P : Forest → Prop) (n : ℕ) (x g : ℤ) :
    0 ≤ loadAt U P n x g :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (treeWeight_pos _).le (Nat.cast_nonneg _)

theorem loadAt_zero (U : ℤ) (P : Forest → Prop) (n : ℕ) (g : ℤ) :
    loadAt U P n 0 g = restrictedTotal P n := by
  classical
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : P t <;> cases t <;> simp [tally, markedMass, h]

theorem loadAt_top (hx : 0 < x) (hu : U ≤ x) (P : Forest → Prop) (n : ℕ) (g : ℤ) :
    loadAt U P n x g = 0 := by
  apply Finset.sum_eq_zero
  intro t _
  cases t <;> simp [tally, hx.ne', hu.not_gt]

theorem childGap_steps (hg : 0 ≤ g) :
    childGap g 0 = max 0 (g - 1) ∧ childGap g 1 = g ∧ childGap g 2 = g + 1 := by
  simp only [childGap, offspring, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
