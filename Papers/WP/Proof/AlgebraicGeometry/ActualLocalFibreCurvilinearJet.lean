import Papers.WP.Proof.AlgebraicGeometry.ActualArtinianCurvilinearPresentation
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! The image of an actual first-order parameter at a node removes one
maximal-ideal generator in its local projection fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open IsLocalRing
open Polynomial

namespace WP.AlgebraicGeometry

variable {K A B : Type} [Field K] [CommRing A] [CommRing B]
  [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]

/-- Changing one of two original maximal-ideal generators by a term in
its square preserves the actual generating pair. -/
theorem actualLocalParameters_replaceModuloSquare (u v t : A)
    (hUV : maximalIdeal A = Ideal.span {u, v})
    (hJet : t - u ∈ maximalIdeal A ^ 2) :
    maximalIdeal A = Ideal.span {t, v} := by
  have hu : u ∈ maximalIdeal A := hUV.symm ▸ Ideal.subset_span (by simp)
  have hv : v ∈ maximalIdeal A := hUV.symm ▸ Ideal.subset_span (by simp)
  have ht : t ∈ maximalIdeal A := by
    have h := Ideal.pow_le_self (show 2 ≠ 0 by decide) hJet
    rw [← sub_add_cancel t u]
    exact Ideal.add_mem _ h hu
  apply le_antisymm
  · apply Submodule.le_of_le_smul_of_le_jacobson_bot
      (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson ⊥)
    rw [smul_eq_mul, ← pow_two]
    nth_rw 1 [hUV]
    apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with he | hz
    · apply Submodule.mem_sup.mpr
      refine ⟨t, Ideal.subset_span (by simp), -(t - u), (maximalIdeal A ^ 2).neg_mem hJet, ?_⟩
      rw [he]
      ring
    · apply (le_sup_left : Ideal.span {t, v} ≤ Ideal.span {t, v} ⊔ maximalIdeal A ^ 2)
      exact Ideal.subset_span (Set.mem_insert_of_mem _ hz)
  · exact Ideal.span_le.mpr (Set.insert_subset_iff.mpr ⟨ht, Set.singleton_subset_iff.mpr hv⟩)

/-- The original local fibre has the remaining parameter as its actual
principal maximal ideal when the projection kills the prescribed direction. -/
theorem actualLocalFibre_maximalIdeal_principal (ρ : A →+* B) (hSurj : Function.Surjective ρ)
    (u v t : A) (hUV : maximalIdeal A = Ideal.span {u, v})
    (hJet : t - u ∈ maximalIdeal A ^ 2) (hFibre : ρ t = 0) :
    maximalIdeal B = Ideal.span {ρ v} := by
  rw [← map_maximalIdeal_of_surjective ρ hSurj,
    actualLocalParameters_replaceModuloSquare u v t hUV hJet, Ideal.map_span]
  simp only [Set.image_insert_eq, Set.image_singleton, hFibre]
  exact le_antisymm
    (Ideal.span_le.mpr (Set.insert_subset_iff.mpr
      ⟨Ideal.zero_mem _, Ideal.subset_span⟩))
    (Ideal.span_mono (Set.subset_insert _ _))

/-- An actual local Artinian projection fibre with the specified nodal
jet is the truncated polynomial algebra in its remaining parameter. -/
theorem actualLocalFibre_truncatedPolynomial_of_jet [Algebra K B] [IsArtinianRing B]
    (ρ : A →+* B) (hSurj : Function.Surjective ρ) (ε : B →ₐ[K] K)
    (u v t : A) (hUV : maximalIdeal A = Ideal.span {u, v})
    (hJet : t - u ∈ maximalIdeal A ^ 2) (hFibre : ρ t = 0) :
    ∃ (d : ℕ) (e : AdjoinRoot ((X : K[X]) ^ d) ≃ₐ[K] B), 0 < d ∧
      e (AdjoinRoot.root ((X : K[X]) ^ d)) = ρ v := by
  apply actualArtinianLocalTruncatedPolynomialEquiv ε (ρ v)
  have hKer : (RingHom.ker ε.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ε.toRingHom
      (fun c => ⟨algebraMap K B c, by change ε (algebraMap K B c) = c; simp⟩)
  rw [eq_maximalIdeal hKer]
  exact actualLocalFibre_maximalIdeal_principal ρ hSurj u v t hUV hJet hFibre

end WP.AlgebraicGeometry
