import Papers.WP.Proof.AlgebraicGeometry.ActualConicSocleCorrection

/-! Lift the affine and infinity coordinates together with both marked values. -/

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

theorem changed {r u v w : B} (h : r ∣ u - v) (k : r ∣ v - w) : r ∣ u - w := by
  simpa only [sub_add_sub_cancel] using dvd_add h k

theorem changed_map {u v : B} (f : B →ₐ[A] D) (h : δ ∣ u - v) :
    κ e ∣ f u - f v := by
  simpa only [AlgHom.commutes, map_sub] using map_dvd f h

theorem changed_eval {u v : B} (f : B →ₐ[A] A) (h : δ ∣ u - v) :
    e ∣ f u - f v := changed_map f h

theorem Generates.change {a b c d : B} (hg : Generates A δ a b)
    (ha : δ ∣ c - a) (hb : δ ∣ d - b) : Generates A δ c d := by
  let f := Ideal.Quotient.mkₐ A (Ideal.span {δ})
  have hp {u v : B} (h : δ ∣ u - v) : f u = f v := by
    rw [← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
  change Algebra.adjoin A ({f c, f d} : Set (B ⧸ Ideal.span {δ})) = ⊤
  rw [hp ha, hp hb]
  exact hg

theorem overlap_change {a b c d : B} (h : δ ∣ a * b - 1)
    (ha : δ ∣ c - a) (hb : δ ∣ d - b) : δ ∣ c * d - 1 := by
  have h' : c * d - 1 = d * (c - a) + a * (d - b) + (a * b - 1) := by ring
  rw [h']
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)) h

private theorem normalize_one (he : e * e = 0) {z : A} (hz : e ∣ z - 1) :
    ∃ c : A, z * (1 - e * c) = 1 := by
  obtain ⟨c, hc⟩ := hz
  refine ⟨c, ?_⟩
  rw [sub_eq_iff_eq_add.mp hc]
  linear_combination - (c ^ 2) * he

private theorem normalize_pair (he : e * e = 0) {s t : B} (h : s * t = 1) (c : A) :
    adjust e s (C c) * adjust e t (C (-c)) = 1 := by
  unfold adjust
  rw [aeval_C, aeval_C, map_neg]
  have h₀ : δ * δ = 0 := square_zero_map he
  linear_combination h - (s * t * (ι c) ^ 2) * h₀

private theorem adjust_preserves (p : Polynomial A) (h : δ * (x * y) = 0) :
    adjust e x p * y = x * y := by
  unfold adjust
  linear_combination - (aeval x p) * h

/-- The transition is corrected together with its two marked values. The last
identity lets us normalize the other branch independently. -/
theorem correct_axis (he : e * e = 0) (i : B →ₐ[A] H) (j : D →ₐ[A] H)
    (s : B →ₐ[A] A) (v : D →ₐ[A] A) (p : D)
    (hg : Generates A (η e) (i x) (j p)) (h : η e ∣ i x * j p - 1)
    (hs : e ∣ s x - 1) (hv : e ∣ v p) :
    ∃ (u : B) (q : D), δ ∣ u - x ∧ κ e ∣ q - p ∧
      i u * j q = 1 ∧ s u = 1 ∧ v q = 0 ∧
      ∀ y : B, δ * (x * y) = 0 → u * y = x * y := by
  let p₀ := p - κ (v p)
  have hp : κ e ∣ p₀ - p := by
    change κ e ∣ p - κ (v p) - p
    rw [sub_right_comm, sub_self, zero_sub, dvd_neg]
    exact map_dvd (κ) hv
  have hv₀ : v p₀ = 0 := by
    rw [show p₀ = p - κ (v p) from rfl, map_sub, AlgHom.commutes]
    exact sub_self _
  have h₀ : η e ∣ i x - i x := by rw [sub_self]; exact dvd_zero _
  have h₁ := changed_map j hp
  obtain ⟨a, b, hab⟩ := correct_overlap (hg.change h₀ h₁) he (overlap_change h h₀ h₁)
  let x₁ := adjust e x a
  let p₁ := adjust e p₀ b
  have hxp : i x₁ * j p₁ = 1 := by
    unfold x₁ p₁
    rw [adjust_map, adjust_map, hab]
  have hv₁ : v p₁ = 0 := by
    unfold p₁
    rw [adjust_map, hv₀, adjust_zero]
  have hx₁ : δ ∣ x₁ - x := adjust_change a
  have hp₁ : κ e ∣ p₁ - p := changed (adjust_change b) hp
  obtain ⟨c, hc⟩ := normalize_one he (changed (changed_eval s hx₁) hs)
  refine ⟨adjust e x₁ (C c), adjust e p₁ (C (-c)), changed (adjust_change _) hx₁,
    changed (adjust_change _) hp₁, ?_, ?_, ?_, ?_⟩
  · rw [adjust_map i, adjust_map j]
    exact normalize_pair he hxp c
  · rw [adjust_map, adjust, aeval_C]
    exact hc
  · rw [adjust_map, hv₁, adjust_zero]
  intro y hy
  have hxy : x₁ * y = x * y := adjust_preserves a hy
  have hy' : δ * (x₁ * y) = 0 := by rw [hxy, hy]
  exact (adjust_preserves _ hy').trans hxy

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
