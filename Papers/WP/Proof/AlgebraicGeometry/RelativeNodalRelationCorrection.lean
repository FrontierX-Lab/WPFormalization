import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Improving a binary node equation by one order in the base ideal. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsLocalRing

namespace WP.AlgebraicGeometry

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Coefficient lifts and two lifted generators write every element as a constant plus coordinate terms modulo the base maximal ideal. -/
theorem relativeNodalCoordinateDecomposition [IsLocalRing A] [IsLocalRing B]
    (f : A →+* B) (u v : B) (hres : Function.Surjective ((residue B).comp f))
    (hmax : maximalIdeal B ≤ (maximalIdeal A).map f ⊔ Ideal.span {u, v}) (b : B) :
    ∃ a : A, ∃ p q e : B, e ∈ (maximalIdeal A).map f ∧ b = f a + u * p + v * q + e := by
  obtain ⟨a, ha⟩ := hres (residue B b)
  have hb : b - f a ∈ maximalIdeal B := by
    apply (residue_eq_zero_iff _).mp
    rw [map_sub, ← RingHom.comp_apply, ha, sub_self]
  obtain ⟨e, he, w, hw, hsum⟩ := Submodule.mem_sup.mp (hmax hb)
  obtain ⟨p, q, hw⟩ := Ideal.mem_span_pair.mp hw
  refine ⟨a, p, q, e, he, ?_⟩
  linear_combination -(hsum : e + w = b - f a) - hw

private theorem idealMapPow_expansion (f : A →+* B) (I : Ideal A) (n : ℕ)
    {z : B} (hz : z ∈ (I.map f) ^ n) :
    ∃ c : (↥(I ^ n)) →₀ B, z = ∑ r ∈ c.support, c r * f r.1 := by
  rw [← Ideal.map_pow, Ideal.map] at hz
  have hrange : f '' (↑(I ^ n) : Set A) = Set.range (fun r : ↥(I ^ n) => f r.1) := by
    ext y
    simp only [Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨x, hx, hxy⟩ => ⟨⟨x, hx⟩, hxy⟩, fun ⟨x, hxy⟩ => ⟨x.1, x.2, hxy⟩⟩
  rw [hrange] at hz
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  exact ⟨c, by simpa only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hc.symm⟩

/-- A binary relation modulo the `n`th base power lifts to the next power, with coordinate and parameter corrections in the `n`th powers. -/
theorem relativeNodalRelation_correct (f : A →+* B) (I : Ideal A) (u v : B) (h : A) (n : ℕ)
    (hn : 1 ≤ n) (herr : u * v - f h ∈ (I.map f) ^ n)
    (hcoeff : ∀ b : B, ∃ a : A, ∃ p q e : B, e ∈ I.map f ∧ b = f a + u * p + v * q + e) :
    ∃ u' v' : B, ∃ h' : A,
      u' - u ∈ (I.map f) ^ n ∧ v' - v ∈ (I.map f) ^ n ∧
      h' - h ∈ I ^ n ∧ u' * v' - f h' ∈ (I.map f) ^ (n + 1) := by
  classical
  let J := I.map f
  obtain ⟨c, hc⟩ := idealMapPow_expansion f I n herr
  let s := c.support
  choose a p q e he hsplit using fun r : ↥(I ^ n) => hcoeff (c r)
  let du : B := ∑ r ∈ s, q r * f r.1
  let dv : B := ∑ r ∈ s, p r * f r.1
  let dh : A := ∑ r ∈ s, a r * r.1
  let rem : B := ∑ r ∈ s, e r * f r.1
  have hf (r : ↥(I ^ n)) : f r.1 ∈ J ^ n := by
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem f r.2
  have hdu : du ∈ J ^ n := Submodule.sum_mem _ fun r _ => (J ^ n).mul_mem_left _ (hf r)
  have hdv : dv ∈ J ^ n := Submodule.sum_mem _ fun r _ => (J ^ n).mul_mem_left _ (hf r)
  have hdh : dh ∈ I ^ n := Submodule.sum_mem _ fun r _ => (I ^ n).mul_mem_left _ r.2
  have hrem : rem ∈ J ^ (n + 1) := by
    rw [pow_succ']
    exact Submodule.sum_mem _ fun r _ => Ideal.mul_mem_mul (he r) (hf r)
  have hcross : du * dv ∈ J ^ (n + 1) := by
    apply Ideal.pow_le_pow_right (show n + 1 ≤ n + n by omega)
    rw [pow_add]
    exact Ideal.mul_mem_mul hdu hdv
  have hErr : u * v - f h = f dh + u * dv + v * du + rem := by
    rw [hc]
    dsimp [dh, dv, du, rem]
    simp only [map_sum, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [hsplit r]
    ring
  refine ⟨u - du, v - dv, h + dh, ?_, ?_, by simpa using hdh, ?_⟩
  · simpa using (J ^ n).neg_mem hdu
  · simpa using (J ^ n).neg_mem hdv
  · have hnew : (u - du) * (v - dv) - f (h + dh) = du * dv + rem := by
      rw [map_add]
      linear_combination hErr
    rw [hnew]
    exact (J ^ (n + 1)).add_mem hcross hrem

end WP.AlgebraicGeometry
