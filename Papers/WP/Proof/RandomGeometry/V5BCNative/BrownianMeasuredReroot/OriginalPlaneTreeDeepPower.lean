import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDeepStep

/-! The correction absorbs the entire sibling term. At bounded
altitude a direct estimate supplies the initial value. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

variable {U : ℤ} {P : Forest → Prop} {x g : ℤ} {W : ℝ}

theorem loadAt_advance {n : ℕ} {L C R S : ℝ} (hx : 0 < x) (hu : x < U) (hg : 0 ≤ g)
    (hl : loadAt U P n (x - 1) (max 0 (g - 1)) ≤ L)
    (hc : loadAt U P n x g ≤ C)
    (hr : loadAt U P n (x + 1) (g + 1) ≤ R)
    (hs : (L + C + R) * 2 ≤ (6 + S) * C)
    (ha : permits n x g ≤ 6 - S) : loadAt U P (n + 1) x g ≤ C := by
  have hp : 0 ≤ permits n x g := Finset.sum_nonneg fun _ _ => restricted_nonneg _ _
  have hh := mul_le_mul ha hc (loadAt_nonneg _ _ _ _ _) (hp.trans ha)
  linarith only [loadAt_step hx hu hg P n, hh, hl, hc, hr, hs]

def steepBase : ℝ := steep (10 ^ 15)

theorem steepBase_pos : 0 < steepBase := steep_pos (by norm_num)

theorem loadAt_potential (hw : 0 ≤ W) (ht : ∀ n, restrictedTotal P n ≤ W)
    (U : ℤ) (n : ℕ) (hx : 0 ≤ x) (hg : 0 ≤ g) :
    loadAt U P n x g ≤ W / steepBase * potential x g := by
  have hm : 0 ≤ W / steepBase := div_nonneg hw steepBase_pos.le
  induction n generalizing x g with
  | zero =>
    simp only [loadAt, trees, Finset.sum_empty]
    exact mul_nonneg hm ((steep_pos hx).le.trans (steep_le_potential hx hg))
  | succ n ih =>
    rcases le_or_gt x (10 ^ 15) with hl | hl
    · refine (loadAt_crude hw ht _ _ hx hg).trans ?_
      have h : steepBase ≤ potential x g := (steep_anti hx hl).trans (steep_le_potential hx hg)
      exact (div_mul_cancel₀ W steepBase_pos.ne').ge.trans (mul_le_mul_of_nonneg_left h hm)
    rcases lt_or_ge x U with hu | hu
    · refine loadAt_advance (by omega) hu hg (ih (by omega) (le_max_left _ _))
        (ih hx hg) (ih (by omega) (by omega)) ?_ (permits_loss hl.le n g)
      linarith only [mul_le_mul_of_nonneg_left (potential_balance hl.le hg) hm]
    rw [loadAt_top (by omega) hu]
    exact mul_nonneg hm ((steep_pos hx).le.trans (steep_le_potential hx hg))

def steepConstant : ℝ := (1 + 10 ^ 10) / steepBase

theorem steepConstant_pos : 0 < steepConstant :=
  div_pos (by norm_num) steepBase_pos

theorem loadAt_power (hw : 0 ≤ W) (ht : ∀ n, restrictedTotal P n ≤ W)
    (U : ℤ) (n : ℕ) (hx : 0 ≤ x) (hg : 0 ≤ g) :
    loadAt U P n x g ≤ steepConstant * W * steep x := by
  have h₀ : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have h₁ : slope x ≤ steep x :=
    div_le_self (steep_pos hx).le (one_le_pow₀ (by linarith))
  have h₂ := mul_le_mul (cushion_le hg) h₁ (slope_nonneg hx) (by norm_num)
  have h₃ : potential x g ≤ (1 + 10 ^ 10) * steep x := by
    unfold potential
    linarith only [h₂]
  exact (loadAt_potential hw ht U n hx hg).trans
    ((mul_le_mul_of_nonneg_left h₃ (div_nonneg hw steepBase_pos.le)).trans_eq
      (by unfold steepConstant; ring))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
