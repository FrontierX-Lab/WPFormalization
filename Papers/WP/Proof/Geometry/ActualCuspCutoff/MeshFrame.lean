import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshPower
/-! Normal coordinates at a uniform scale and separated sites. -/
noncomputable section
set_option autoImplicit false
open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace WP.V5.Spectral.PlanarCutoffs.Mesh

/-- Distances measured in units of the mesh size. -/
structure Frame (X : Type*) [MetricSpace X] (δ ε : ℝ) where
  scale : 0 < δ
  positive : 0 < ε
  small : ε ≤ 1 / 10 ^ 20
  log : X → X → ℂ
  norm : ∀ x y, ‖log x y‖ = dist x y / δ
  onto : ∀ x v, ‖v‖ ≤ 30 → ∃ y, log x y = v
  estimate : ∀ x y p, ‖log x y‖ ≤ 30 → ‖log x p‖ ≤ 30 →
    |‖log y p‖ ^ 2 - ‖log x p - log x y‖ ^ 2| ≤ ε * ‖log x y‖ ^ 2

variable {X V : Type*} [MetricSpace X] {δ ε : ℝ}

namespace Frame

variable (F : Frame X δ ε)

def d (x y : X) : ℝ := ‖F.log x y‖

theorem eq (x y : X) : F.d x y = dist x y / δ := F.norm x y

theorem nn (x y : X) : 0 ≤ F.d x y := norm_nonneg _

theorem comm (x y : X) : F.d x y = F.d y x := by
  rw [F.eq, F.eq, dist_comm]

theorem tri (x y z : X) : F.d x z ≤ F.d x y + F.d y z := by
  rw [F.eq, F.eq, F.eq, ← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle x y z) F.scale.le

@[simp] theorem self (x : X) : F.d x x = 0 := by rw [F.eq, dist_self, zero_div]

@[simp] theorem log_self (x : X) : F.log x x = 0 := norm_eq_zero.mp (F.self x)

theorem ct (p : X) : Continuous (fun x => F.d x p) := by
  simp_rw [F.eq]
  fun_prop

theorem bound {x y p : X} (hy : F.d x y ≤ 30) (hp : F.d x p ≤ 30) :
    |F.d y p ^ 2 - ‖F.log x p - F.log x y‖ ^ 2| ≤ 900 * ε := by
  apply (F.estimate x y p hy hp).trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by change F.d x y ^ 2 ≤ 900
                                       nlinarith [F.nn x y]) F.positive.le

theorem sep {x y p : X} (hy : F.d x y ≤ 30) (hp : F.d x p ≤ 30)
    (h : 1 ≤ F.d y p) : 1 / 2 ≤ ‖F.log x p - F.log x y‖ := by
  have he := (abs_le.mp (F.bound hy hp)).2
  nlinarith [F.small, norm_nonneg (F.log x p - F.log x y)]

theorem expansion {x y p : X} (hy : F.d x y ≤ 30) (hp : F.d x p ≤ 30) :
    |F.d y p ^ 2 - F.d x p ^ 2 + 2 * ⟪F.log x y, F.log x p⟫_ℝ - F.d x y ^ 2| ≤
      ε * F.d x y ^ 2 := by
  rw [show F.d y p ^ 2 - F.d x p ^ 2 + 2 * ⟪F.log x y, F.log x p⟫_ℝ - F.d x y ^ 2 =
      F.d y p ^ 2 - ‖F.log x p - F.log x y‖ ^ 2 by
        rw [norm_sub_sq_real, real_inner_comm]
        unfold d
        ring]
  exact F.estimate x y p hy hp

end Frame

structure Net (F : Frame X δ ε) (V : Type*) where
  site : V → X
  sep : ∀ i j, i ≠ j → 1 ≤ F.d (site i) (site j)
  cover : ∀ x, ∃ i, F.d x (site i) ≤ 1

variable {F : Frame X δ ε}

def Good (w : V → ℝ) : Prop := ∀ i, w i ∈ Icc (0 : ℝ) (1 / 10000)

namespace Net

variable (N : Net F V)

def power (w : V → ℝ) (x : X) (i : V) : ℝ := F.d x (N.site i) ^ 2 - w i

def plane (w : V → ℝ) (x : X) (v : ℂ) (i : V) : ℝ :=
  N.power w x i - 2 * ⟪v, F.log x (N.site i)⟫_ℝ

def near (w : V → ℝ) (x : X) (r : ℝ) (i : V) : Prop :=
  ∀ j, N.power w x i ≤ N.power w x j + r

def close (w : V → ℝ) (x : X) (t r : ℝ) (i : V) : Prop :=
  F.d x (N.site i) ≤ 3 ∧ |N.power w x i - t| ≤ r

def protectedSites (w : V → ℝ) : Prop :=
  ∀ x t i j k l, i ≠ j → i ≠ k → j ≠ k → l ≠ i → l ≠ j → l ≠ k →
    N.close w x t (10 ^ 11 * ε) i → N.close w x t (10 ^ 11 * ε) j →
    N.close w x t (10 ^ 11 * ε) k → ¬ N.close w x t (10 ^ 11 * ε) l

theorem power_le {w : V → ℝ} (hw : Good w) (x : X) :
    ∃ i, N.power w x i ≤ 1 := by
  obtain ⟨i, hi⟩ := N.cover x
  refine ⟨i, ?_⟩
  unfold power
  nlinarith [(hw i).1, F.nn x (N.site i)]

theorem near_dist {w : V → ℝ} (hw : Good w) {x : X} {i : V} {r : ℝ}
    (hr : r ≤ 1) (h : N.near w x r i) : F.d x (N.site i) ≤ 2 := by
  obtain ⟨j, hj⟩ := N.power_le hw x
  have ht := (h j).trans (add_le_add hj hr)
  unfold power at ht
  nlinarith [(hw i).2]

theorem plane_eq (w : V → ℝ) (x : X) (v : ℂ) (i : V) :
    N.plane w x v i + ‖v‖ ^ 2 = ‖F.log x (N.site i) - v‖ ^ 2 - w i := by
  rw [norm_sub_sq_real, real_inner_comm]
  unfold plane power Frame.d
  ring

theorem plane_bound (w : V → ℝ) {x z : X} {i : V}
    (hz : F.d x z ≤ 30) (hi : F.d x (N.site i) ≤ 30) :
    |N.power w z i - (N.plane w x (F.log x z) i + F.d x z ^ 2)| ≤ 900 * ε := by
  change |N.power w z i - (N.plane w x (F.log x z) i + ‖F.log x z‖ ^ 2)| ≤ _
  rw [N.plane_eq]
  unfold power
  simpa only [sub_sub_sub_cancel_right] using F.bound hz hi

end Net

end WP.V5.Spectral.PlanarCutoffs.Mesh
