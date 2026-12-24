import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSweepCount

/-! Two metrics on a set of representatives. Only the larger one is
assumed to admit an inward point. -/

noncomputable section
set_option autoImplicit false
open Finset
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison.Sweep

structure Geometry (A : Type*) where
  d : A → A → ℝ
  D : A → A → ℝ
  z : A → ℝ
  symm : ∀ x y, d x y = d y x
  flip : ∀ x y, D x y = D y x
  tri : ∀ x y t, d x t ≤ d x y + d y t
  upper : ∀ x y, d x y ≤ D x y
  lower : ∀ x y, z x - z y ≤ d x y
  inward : ∀ x y a, 0 ≤ a → ∃ u, D x u ≤ a ∧ D u y ≤ max 0 (D x y - a)

namespace Geometry

variable {A : Type*} (G : Geometry A)
variable {n i : ℕ} {a r : ℝ} {x : ℕ → A}

def Steps (n : ℕ) (a : ℝ) (x : ℕ → A) : Prop :=
  ∀ i ≤ n, G.d (x i) (x (i + 1)) ≤ a

/-- The descending segment may meet the old path anywhere on an edge. -/
def Contact (n : ℕ) (a : ℝ) (x : ℕ → A) (i : ℕ) : Prop :=
  ∃ k : ℕ, i < k ∧ k < n ∧ ∃ (r : ℝ) (y : A), 0 ≤ r ∧ r ≤ a ∧
    G.d (x (k + 1)) y ≤ r ∧ G.d y (x (k + 2)) ≤ a - r ∧
    G.z (x (i + 1)) - G.z y = ((k - i : ℕ) : ℝ) * a + r ∧
    G.D (x (i + 1)) y ≤ ((k - i : ℕ) : ℝ) * a + r

theorem contact_drop (ha : 0 < a) (h : G.Steps n a x) (hc : G.Contact n a x i) :
    G.z (x (i + 2)) < G.z (x (i + 1)) := by
  obtain ⟨k, hk, hn, r, y, _, _, h₁, _, h₂, _⟩ := hc
  have hi : i + 1 ≤ k := hk
  have hgap (l : ℕ) (hl : i + 1 ≤ l) (hl' : l ≤ k) :
      G.z (x (i + 2)) - G.z (x (l + 1)) ≤ ((l : ℝ) - i - 1) * a := by
    induction l, hl using Nat.le_induction with
    | base => simp
    | succ l _ ih =>
      rw [Nat.cast_succ]
      linarith only [ih (by omega), (G.lower _ _).trans (h (l + 1) (by omega))]
  rw [Nat.cast_sub hk.le] at h₂
  linarith only [ha, hgap k hi le_rfl, (G.lower _ _).trans h₁, h₂]

theorem divide (ha : 0 ≤ a) (hr : 0 ≤ r) (x y : A) (l : ℕ)
    (hz : G.z x - G.z y = (l : ℝ) * a + r)
    (hd : G.D x y ≤ (l : ℝ) * a + r) :
    ∃ f : ℕ → A, f 0 = x ∧ G.D (f l) y ≤ r ∧
      ∀ j < l, G.D (f j) (f (j + 1)) ≤ a ∧ G.z (f j) - G.z (f (j + 1)) = a := by
  induction l generalizing x with
  | zero =>
    exact ⟨fun _ => x, rfl, by simpa using hd, fun _ h => by omega⟩
  | succ l ih =>
    obtain ⟨u, h₁, h₂⟩ := G.inward x y a ha
    rw [Nat.cast_succ] at hz hd
    have h₃ : G.D u y ≤ l * a + r := h₂.trans (max_le (by positivity) (by linarith))
    have h₄ := (G.lower _ _).trans ((G.upper _ _).trans h₁)
    have h₅ := (G.lower _ _).trans ((G.upper _ _).trans h₃)
    obtain ⟨f, hf, hd', hg⟩ := ih u (by linarith only [hz, h₄, h₅]) h₃
    refine ⟨fun j => Nat.casesOn j x f, rfl, hd', ?_⟩
    rintro (_ | j) hj
    · change G.D x (f 0) ≤ a ∧ G.z x - G.z (f 0) = a
      rw [hf]
      exact ⟨h₁, by linarith only [hz, h₄, h₅]⟩
    · exact hg j (by omega)

end Geometry
end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison.Sweep
