import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeArmSeparation

/-! A finite metric formulation. The central mesh and the third arm may
have small distance errors, but their separation is strict at that scale. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison LimitComparison.Sweep

variable {V : Type} {q : Observation} {n i : ℕ} {a R ε : ℝ}

def Fan (D : V → V → ℝ) (root low mark : V) (A : ℝ) (k j i : ℕ) (ε : ℝ) : Prop :=
  let n : ℕ := 2 ^ j
  2 ^ (j - k) ≤ i ∧ i + 2 ^ (j - k) < n ∧
  ∃ (y : ℕ → V) (z : ℝ → V) (a R : ℝ), 0 < a ∧
    A⁻¹ ≤ ((n : ℝ) + 1) * a ∧ ((n : ℝ) + 1) * a ≤ A ∧ (3 / 2) ^ j * a < R ∧
    y 0 = root ∧ z 0 = y (i + 1) ∧ D (y (n + 1)) low ≤ ε ∧
    |D root low - ((n : ℝ) + 1) * a| ≤ ε ∧
    (∀ l ≤ n, D (y l) (y (l + 1)) ≤ a + ε) ∧
    (∀ r, 0 ≤ r → r ≤ R → |D (z r) mark - (R - r)| ≤ ε) ∧
    (∀ r t, 0 ≤ r → r ≤ t → t ≤ R → |D (z r) (z t) - (t - r)| ≤ ε) ∧
    Separated D n i a R ε y z ∧ Separated D n (n - 1 - i) a R ε (Geometry.back n y) z

def Approximates (q : Observation) (D : V → V → ℝ) (f : I → V) (low mark : V) (ε : ℝ) : Prop :=
  (∀ s t, |D (f s) (f t) - q.1.2 (s, t)| ≤ ε) ∧
  (∀ s, |D (f s) mark - q.1.2 (s, q.2)| ≤ ε) ∧
  (∀ s, |D (f s) low - (q.1.1.2 s + pathNegativeMinimum q.1.1.2)| ≤ ε)

private theorem separated_map {D : V → V → ℝ} {f : I → V} {low mark : V}
    {y : ℕ → I} {z : ℝ → I}
    (h : Separated (fun s t => q.1.2 (s, t)) n i a R (2 * ε) y z)
    (hm : Approximates q D f low mark ε) :
    Separated D n i a R ε (f ∘ y) (f ∘ z) := by
  intro k hik hkn r hr hr' b hb
  have he := h k hik hkn r hr hr' hb
  change 2 * ε < max (q.1.2 (y (k + 1), z b) - r) (q.1.2 (y (k + 2), z b) - (a - r)) at he
  rw [lt_max_iff] at he ⊢
  simp only [Function.comp_apply]
  rcases he with h₁ | h₂
  · exact Or.inl (by linarith only [h₁, (abs_le.mp (hm.1 (y (k + 1)) (z b))).1])
  · exact Or.inr (by linarith only [h₂, (abs_le.mp (hm.1 (y (k + 2)) (z b))).1])

theorem eventual_fan {A : ℝ} {k j : ℕ}
    (hq : MetricBounds q.1) (hl : ∀ s t : I, q.1.1.2 s - q.1.1.2 t ≤ q.1.2 (s, t))
    (hs : q ∈ distantStar A k j i) :
    ∀ᶠ l : ℕ in atTop, ∀ (U : Type) (D : U → U → ℝ) (f : I → U) (low mark : U),
      Approximates q D f low mark (tolerance l) →
        Fan D (f 0) low mark A k j i (tolerance l) := by
  let n : ℕ := 2 ^ j
  obtain ⟨⟨hA, hA', hi, hi', y, z, a, ha, h₀, h₁, hd, hy, hz, ht, he, hr, hu⟩, hf⟩ := hs
  have hi₀ : i < n := (Nat.le_add_right _ _).trans_lt hi'
  have hrad := mesh_radius hq hl h₀ h₁ hd hy (Nat.succ_le_succ hi₀.le)
  rw [Nat.cast_succ, Nat.succ_eq_add_one, ← hz] at hrad
  have hfar := far_arm hq ha hd hf (z 0) hrad
  let R := q.1.2 (z 0, q.2)
  filter_upwards [eventual_separation hq ha he hr, eventual_separation hq ha he hu]
    with l h₁' h₂' U D f low mark hm
  refine ⟨hi, hi', f ∘ y, f ∘ z, a, R, ha, hA.trans_eq hd.symm, hd.trans_le hA', hfar,
    congrArg f h₀, congrArg f hz, ?_, ?_, ?_, ?_, ?_, separated_map h₁' hm,
    separated_map h₂' hm⟩
  · have h := hm.2.2 (y (n + 1))
    rw [h₁, neg_add_cancel, sub_zero] at h
    exact (le_abs_self _).trans h
  · rw [hd]
    exact hm.2.2 0
  · intro m hmn
    simp only [Function.comp_apply]
    linarith only [hy m hmn, (abs_le.mp (hm.1 (y m) (y (m + 1)))).2]
  · intro r hu hv
    rw [show R - r = _ from (ht r hu hv).symm]
    exact hm.2.1 _
  · intro r t h₁ h₂ h₃
    rw [← he r t h₁ h₂ h₃]
    exact hm.1 _ _

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
