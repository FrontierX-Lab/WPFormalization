import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShieldTracks

/-! Cuts in a contour interval protected against corner changes below a
specified label. Nested intervals inherit the protection. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
open Visibility

variable {V : Type} {c : CyclicLabelledContour V} {a b A B d : ℕ} {cap : ℤ}

def Anchor (c : CyclicLabelledContour V) (a b : ℕ) (cap : ℤ) (d : ℕ) : Prop :=
  ∀ u v, a ≤ u → u ≤ b → a ≤ v → v ≤ b → c.corner u = c.corner v →
    c.label (c.corner u) ≤ cap → (u < d ↔ v < d)

theorem Anchor.inner (hl : Anchor c a b cap A) (hr : Anchor c a b cap (B + 1))
    (hd : A ≤ d) (hd' : d ≤ B + 1) (hi : Anchor c A B cap d) : Anchor c a b cap d := by
  intro u v ha hb ha' hb' he hx
  have h₁ := hl u v ha hb ha' hb' he hx
  have h₂ := hr u v ha hb ha' hb' he hx
  by_cases hu : A ≤ u ∧ u ≤ B
  · exact hi u v hu.1 hu.2 (by omega) (by omega) he hx
  · omega

theorem Anchor.swap {p : ℤ} (hp : p ≤ cap)
    (hl : Anchor c a b cap A) (hr : Anchor c a b cap (B + 1))
    (h₀ : cap < c.label (c.corner A)) (h₁ : cap < c.label (c.corner B)) :
    ∀ u v : ℕ, a ≤ u → u ≤ b → a ≤ v → v ≤ b →
      c.corner u = c.corner v → c.label (c.corner u) ≤ p →
      (u ≤ A ↔ v ≤ A) ∧ (B ≤ u ↔ B ≤ v) := by
  intro u v ha hb ha' hb' he hx
  have hu := hx.trans hp
  have hv : c.label (c.corner v) ≤ cap := he ▸ hu
  have h₂ := hl u v ha hb ha' hb' he hu
  have h₃ := hr u v ha hb ha' hb' he hu
  have h₄ : u ≠ A := fun h => (hu.not_gt (h ▸ h₀))
  have h₅ : v ≠ A := fun h => (hv.not_gt (h ▸ h₀))
  have h₆ : u ≠ B := fun h => (hu.not_gt (h ▸ h₁))
  have h₇ : v ≠ B := fun h => (hv.not_gt (h ▸ h₁))
  omega

theorem Tracks.anchor {l r : List Site} (h : Tracks c A (l ++ r)) (hs : Separate cap l r)
    (hb : B + 1 = A + (l ++ r).length) : Anchor c A B cap (A + l.length) := by
  intro u v hu hu' hv hv' he hx
  exact h.separated hs hu (by omega) hv (by omega) he hx

def Region (c : CyclicLabelledContour V) (a b : ℕ) (cap : ℤ) (A : ℕ)
    (t : Forest) (x : ℤ) : Prop :=
  a ≤ A ∧ A + 2 * t.numNodes ≤ b ∧ Tracks c A (sites t x) ∧
    Anchor c a b cap A ∧ Anchor c a b cap (A + 2 * t.numNodes + 1)

theorem Tracks.region {t : Forest} {x : ℤ} (h : Tracks c A (sites t x)) (cap : ℤ) :
    Region c A (A + 2 * t.numNodes) cap A t x := by
  refine ⟨le_rfl, le_rfl, h, ?_, ?_⟩
  · intro u v hu hu' hv hv' _ _
    omega
  · intro u v hu hu' hv hv' _ _
    omega

theorem Region.endpoints {t : Forest} {x : ℤ} (h : Region c a b cap A t x) (hx : cap < x) :
    cap < c.label (c.corner A) ∧ cap < c.label (c.corner (A + 2 * t.numNodes)) := by
  have h₁ := (h.2.2.1 0 (by rw [sites_size]; omega)).1
  have h₂ := (h.2.2.1 (2 * t.numNodes) (by rw [sites_size]; omega)).1
  rw [Nat.add_zero, sites_first] at h₁
  rw [sites_last] at h₂
  exact ⟨hx.trans_eq h₁.symm, hx.trans_eq h₂.symm⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
