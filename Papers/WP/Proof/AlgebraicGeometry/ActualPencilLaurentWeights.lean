import Papers.WP.Proof.AlgebraicGeometry.ActualPencilGradedFree
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Isomorphisms

/-! The two polynomial ranges in Laurent coordinates overlap only in the unit
and miss exactly one coefficient for each primitive generator of weight two. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open WP.AlgebraicGeometry.MarkedCurves.PencilGrad Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Laurent

variable (m r : ℕ)

abbrev Index := Primitive m r × ℤ

def up (p : Primitive m r × ℕ) : Index m r := (p.1, p.2)

def down (p : Primitive m r × ℕ) : Index m r := (p.1, -(weight m r p.1 : ℤ) - p.2)

def gap (i : Fin r) : Index m r := (some (.inr i), -1)

theorem up_injective : Function.Injective (up m r) := by
  rintro ⟨i, n⟩ ⟨j, k⟩ h
  simpa [up] using h

theorem down_injective : Function.Injective (down m r) := by
  rintro ⟨i, n⟩ ⟨j, k⟩ h
  simp only [down, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [Prod.mk.injEq, true_and]
  omega

private theorem in_up (p : Index m r) : p ∈ Set.range (up m r) ↔ 0 ≤ p.2 := by
  constructor
  · rintro ⟨⟨i, n⟩, rfl⟩
    exact Int.natCast_nonneg n
  · intro h
    exact ⟨(p.1, p.2.toNat), Prod.ext rfl (Int.toNat_of_nonneg h)⟩

private theorem in_down (p : Index m r) :
    p ∈ Set.range (down m r) ↔ p.2 ≤ -(weight m r p.1 : ℤ) := by
  constructor
  · rintro ⟨⟨i, n⟩, rfl⟩
    change -(weight m r i : ℤ) - n ≤ -(weight m r i : ℤ)
    omega
  · intro h
    refine ⟨(p.1, (-(weight m r p.1 : ℤ) - p.2).toNat), Prod.ext rfl ?_⟩
    change -(weight m r p.1 : ℤ) - ((-(weight m r p.1 : ℤ) - p.2).toNat : ℤ) = p.2
    omega

theorem inter : Set.range (up m r) ∩ Set.range (down m r) = {(none, 0)} := by
  ext ⟨_ | (i | j), n⟩ <;>
    rw [Set.mem_inter_iff, in_up, in_down] <;> simp [weight] <;> omega

theorem union : Set.range (up m r) ∪ Set.range (down m r) = (Set.range (gap m r))ᶜ := by
  ext ⟨_ | (i | j), n⟩ <;>
    rw [Set.mem_union, in_up, in_down] <;> simp [gap, Set.mem_range, weight] <;> omega

variable (K : Type) [Field K]

abbrev Coeff := Index m r →₀ K
abbrev Plus := Finsupp.supported K K (Set.range (up m r))
abbrev Minus := Finsupp.supported K K (Set.range (down m r))

def residues : Coeff m r K →ₗ[K] (Fin r → K) :=
  LinearMap.pi (fun i => Finsupp.lapply (gap m r i))

theorem ker_residues : (residues m r K).ker = Plus m r K ⊔ Minus m r K := by
  rw [← Finsupp.supported_union, union]
  ext p
  rw [LinearMap.mem_ker, Finsupp.mem_supported']
  change (fun i => p (gap m r i)) = 0 ↔ ∀ a ∉ (Set.range (gap m r))ᶜ, p a = 0
  simp [funext_iff]

theorem surj_residues : Function.Surjective (residues m r K) := by
  intro a
  refine ⟨∑ i : Fin r, Finsupp.single (gap m r i) (a i), ?_⟩
  ext i
  change (∑ j : Fin r, Finsupp.single (gap m r j) (a j)) (gap m r i) = a i
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, gap]

def quotient : (Coeff m r K ⧸ (Plus m r K ⊔ Minus m r K)) ≃ₗ[K] (Fin r → K) := by
  rw [← ker_residues]
  exact (residues m r K).quotKerEquivOfSurjective (surj_residues m r K)

variable {K m r} {M : Type} [AddCommGroup M] [Module K M]

theorem range_of_basis (b : Basis (Primitive m r × ℕ) K M) (f : M →ₗ[K] Coeff m r K)
    (k : Primitive m r × ℕ → Index m r) (hk : ∀ j, f (b j) = Finsupp.single (k j) 1) :
    f.range = Finsupp.supported K K (Set.range k) := by
  rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, Finsupp.supported_eq_span_single]
  have h : (f : M → Coeff m r K) ∘ (b : Primitive m r × ℕ → M) =
      (fun i => Finsupp.single i (1 : K)) ∘ k := funext hk
  rw [← Set.range_comp, ← Set.range_comp, h]

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Laurent
