import Papers.WP.Proof.AlgebraicGeometry.ActualConicMarkedAxisCorrection

/-! Simultaneous lifting of all relations and all four marked coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
local notation "ι" => algebraMap A B

variable {e t : A} {x y : B}

local notation "δ" => ι e

variable {D H : Type} [CommRing D] [CommRing H] [Algebra A D] [Algebra A H]
local notation "κ" => algebraMap A D
local notation "η" => algebraMap A H

variable {D' H' : Type} [CommRing D'] [CommRing H'] [Algebra A D'] [Algebra A H']
local notation "κ'" => algebraMap A D'
local notation "η'" => algebraMap A H'

/-- Correction of one infinity chart once the central lifts have been chosen. -/
private theorem axis_after_node (he : e * e = 0) (i : B →ₐ[A] H) (j : D →ₐ[A] H)
    (s : B →ₐ[A] A) (v : D →ₐ[A] A) (p : D)
    (hg : Generates A (η e) (i x) (j p)) (h : η e ∣ i x * j p - 1)
    (hs : e ∣ s x - 1) (hv : e ∣ v p)
    {z : B} (hz : δ ∣ z - x) :
    ∃ (u : B) (q : D), δ ∣ u - x ∧ κ e ∣ q - p ∧
      i u * j q = 1 ∧ s u = 1 ∧ v q = 0 ∧
      ∀ y : B, δ * (z * y) = 0 → u * y = z * y := by
  have hi := changed_map i hz
  have hj : η e ∣ j p - j p := by rw [sub_self]; exact dvd_zero _
  obtain ⟨u, q, hu, hq, huq, hs', hv', h'⟩ :=
    correct_axis he i j s v p (hg.change hi hj) (overlap_change h hi hj)
      (changed (changed_eval s hz) hs) hv
  exact ⟨u, q, changed hu hz, hq, huq, hs', hv', h'⟩

/-- The four ordered marked sections and both inverse-coordinate transitions
can be normalized simultaneously with the node smoothing equation. The first two
marks are the two points at infinity and the last two are (t,1) and (1,t). -/
theorem lift_marked_coordinates (he : e * e = 0) (ht : e * t = 0)
    (i : B →ₐ[A] H) (j : D →ₐ[A] H) (k : B →ₐ[A] H') (l : D' →ₐ[A] H')
    (s : B →ₐ[A] A) (v : D →ₐ[A] A) (s' : B →ₐ[A] A) (v' : D' →ₐ[A] A)
    (p : D) (q : D')
    (hg : Generates A δ x y) (h : δ ∣ x * y - ι t)
    (hg₁ : Generates A (η e) (i x) (j p)) (h₁ : η e ∣ i x * j p - 1)
    (hg₂ : Generates A (η' e) (k y) (l q)) (h₂ : η' e ∣ k y * l q - 1)
    (hs : e ∣ s x - 1) (hv : e ∣ v p) (hs' : e ∣ s' y - 1) (hv' : e ∣ v' q) :
    ∃ (r : A) (u w : B) (a : D) (b : D'),
      e ∣ r - t ∧ δ ∣ u - x ∧ δ ∣ w - y ∧ κ e ∣ a - p ∧ κ' e ∣ b - q ∧
        e * r = 0 ∧ u * w = ι r ∧ i u * j a = 1 ∧ k w * l b = 1 ∧
        v a = 0 ∧ v' b = 0 ∧ s' u = r ∧ s' w = 1 ∧ s u = 1 ∧ s w = r := by
  obtain ⟨r, u₀, w₀, hr, hu₀, hw₀, her, h₀⟩ := correct_node hg he ht h
  obtain ⟨u, a, hu, ha, hua, hsu, hva, hmul⟩ :=
    axis_after_node he i j s v p hg₁ h₁ hs hv hu₀
  obtain ⟨w, b, hw, hb, hwb, hsw, hvb, hmul'⟩ :=
    axis_after_node he k l s' v' q hg₂ h₂ hs' hv' hw₀
  have hu' : u * w₀ = ι r := (hmul w₀ (by rw [h₀, ← map_mul, her, map_zero])).trans h₀
  have hw' : u * w = ι r := by
    rw [mul_comm, hmul' u (by rw [mul_comm w₀, hu', ← map_mul, her, map_zero]),
      mul_comm, hu']
  have hm₁ := congrArg s' hw'
  have hm₂ := congrArg s hw'
  rw [map_mul, hsw, mul_one, AlgHom.commutes] at hm₁
  rw [map_mul, hsu, one_mul, AlgHom.commutes] at hm₂
  exact ⟨r, u, w, a, b, hr, hu, hw, ha, hb, her, hw', hua, hwb,
    hva, hvb, hm₁, hsw, hsu, hm₂⟩

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
