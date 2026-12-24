import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShelterCeiling

/-! A width certificate at a prescribed level of the original tree.
All coordinates in the stopped subtree are relative to the outer
test level increased by the grid spacing s. -/

noncomputable section
set_option autoImplicit false
open Filter

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

open Flux

def screened (B s r : ℕ) (x : ℤ) (t : Forest) : Prop :=
  let D := x + s + 4 * r
  2000 * (16 * r) ≤ D ∧ D ≤ 5000 * (16 * r) ∧
    -D - 2 * r < floorLabel t 0 ∧ ReverseTree (16 * r) r B D t

def boundedScreen (B s r : ℕ) (H x : ℤ) (t : Forest) : Prop :=
  screened B s r x t ∧ -H < floorLabel (dual t) (-x)

variable {B s r K R : ℕ} {x H : ℤ} {t : Forest}

theorem screened_band (ht : screened B s r x t) :
    -(s : ℤ) - 6 * r < floorLabel t x ∧ floorLabel t x ≤ -(s : ℤ) - 4 * r := by
  obtain ⟨_, _, hl, hu, _⟩ := ht
  have he := floor_shift t 0 x
  rw [zero_add] at he
  omega

theorem boundedScreen_hit (ht : boundedScreen B s r H x t) : hit x t := by
  have h := (screened_band ht.1).2
  unfold hit
  omega

theorem screen_from_mass {ε : ℝ} (h : ∀ (D : ℤ) (H Q : ℕ),
    2000 * band K R ≤ D → D ≤ 5000 * band K R → K * R ≤ Q → Q ≤ H → (H : ℤ) ≤ band K R →
    ∃ F : Finset Forest, (∀ v ∈ F, -D - 2 * K * R < floorLabel v 0 ∧
      ReverseTree H Q B D v) ∧ ε / (band K R : ℝ) ^ 2 ≤ ∑ v ∈ F, treeWeight v)
    (hl : 2000 * band K R ≤ x + s + 4 * ((K * R : ℕ) : ℤ))
    (hu : x + s + 4 * ((K * R : ℕ) : ℤ) ≤ 5000 * band K R) :
    ε / (band K R : ℝ) ^ 2 ≤ amount (screened B s (K * R) x) := by
  have he : band K R = 16 * ((K * R : ℕ) : ℤ) := by
    rw [band, Nat.cast_mul, mul_assoc]
  obtain ⟨F, hf, ha⟩ := h _ (16 * (K * R)) (K * R) hl hu le_rfl
    (Nat.le_mul_of_pos_left _ (by decide)) (by rw [he]; exact_mod_cast le_rfl)
  refine ha.trans (amount_finite F ?_)
  intro t ht
  obtain ⟨h₁, h₂⟩ := hf t ht
  rw [he] at hl hu
  refine ⟨hl, hu, ?_, h₂⟩
  simpa only [Nat.cast_mul, mul_assoc] using h₁

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
