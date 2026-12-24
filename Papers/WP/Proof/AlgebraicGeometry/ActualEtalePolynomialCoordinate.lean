import Papers.WP.Proof.AlgebraicGeometry.ActualFlatPointwiseChartDescent
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Detecting an actual étale polynomial coordinate by its differential. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000

open Algebra KaehlerDifferential TensorProduct

namespace WP.AlgebraicGeometry

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- When the exact sequence has an isomorphism at the relative
differentials, a formally smooth source is étale over the intermediate
coordinate ring of finite presentation. -/
theorem actualEtale_of_formallySmooth_of_differential_iso
    [Algebra.FormallySmooth R T] [Algebra.FinitePresentation S T]
    (h : Function.Bijective (KaehlerDifferential.mapBaseChange R S T)) :
    Algebra.Etale S T := by
  have hδ (x : H1Cotangent S T) : H1Cotangent.δ R S T x = 0 := by
    apply h.injective
    rw [map_zero]
    exact (H1Cotangent.exact_δ_mapBaseChange R S T _).mpr ⟨x, rfl⟩
  have hH : Subsingleton (H1Cotangent S T) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, hy⟩ := (H1Cotangent.exact_map_δ R S T x).mp (hδ x)
    rw [← hy, Subsingleton.elim y 0, map_zero]
  have hΩ : Subsingleton Ω[T⁄S] := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, hy⟩ := KaehlerDifferential.map_surjective R S T x
    obtain ⟨z, hz⟩ := h.surjective y
    rw [← hy]
    exact (KaehlerDifferential.exact_mapBaseChange_map R S T y).mpr ⟨z, hz⟩
  let : Subsingleton Ω[T⁄S] := hΩ
  let : Subsingleton (H1Cotangent S T) := hH
  apply Algebra.Etale.iff_formallyUnramified_and_smooth.mpr
  refine ⟨(Algebra.formallyUnramified_iff S T).mpr hΩ, ⟨?_, inferInstance⟩⟩
  exact (Algebra.formallySmooth_iff S T).mpr ⟨inferInstance, hH⟩

/-- The literal polynomial augmentation is étale when its coordinate
differentials are a basis on the formally smooth source. -/
theorem actualEtale_of_polynomial_coordinate_basis
    {K B : Type} [CommRing K] [CommRing B] [Algebra K B] (n : ℕ)
    (a : Fin n → B) (b : Module.Basis (Fin n) B Ω[B⁄K])
    (hb : ∀ i, b i = D K B (a i)) [Algebra.FormallySmooth K B] :
    let v := MvPolynomial.aeval a
    letI : Algebra (MvPolynomial (Fin n) K) B := v.toRingHom.toAlgebra
    Algebra.FinitePresentation (MvPolynomial (Fin n) K) B →
      Algebra.Etale (MvPolynomial (Fin n) K) B := by
  intro v
  let P := MvPolynomial (Fin n) K
  let : Algebra P B := (v : P →ₐ[K] B).toRingHom.toAlgebra
  intro hFP
  let : Algebra.FinitePresentation P B := hFP
  let : IsScalarTower K P B := IsScalarTower.of_algebraMap_eq fun x => (v.commutes x).symm
  let c := (KaehlerDifferential.mvPolynomialBasis K (Fin n)).baseChange B
  let e := c.equiv b (Equiv.refl _)
  have he : KaehlerDifferential.mapBaseChange K P B = e.toLinearMap := by
    apply c.ext
    intro i
    rw [show c i = (1 : B) ⊗ₜ[P] D K P (MvPolynomial.X i) by simp [c, P]]
    rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    have he' : e (c i) = b i := by simp [e]
    rw [show (1 : B) ⊗ₜ[P] D K P (MvPolynomial.X i) = c i by simp [c, P], LinearEquiv.coe_coe, he', hb]
    congr 1
    exact MvPolynomial.aeval_X a i
  exact actualEtale_of_formallySmooth_of_differential_iso (R := K) (he.symm ▸ e.bijective)

/-- Étaleness of a finitely presented original ring descends from an étale
composite along a faithfully flat, formally étale change of its source ring. -/
theorem actualEtale_of_faithfullyFlat_formallyEtale_postcomp
    [Algebra.FinitePresentation R S] [Module.FaithfullyFlat S T]
    [Algebra.FormallyEtale S T] [Algebra.Etale R T] :
    Algebra.Etale R S := by
  have hFlat : (algebraMap R S).Flat := by
    apply actualRingHomFlat_of_faithfullyFlat_postcomp _ (algebraMap S T)
    · rw [← IsScalarTower.algebraMap_eq]
      exact RingHom.flat_algebraMap_iff.mpr inferInstance
    · exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  have hΩ : Subsingleton (T ⊗[S] Ω[S⁄R]) :=
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).subsingleton
  let : Subsingleton (T ⊗[S] Ω[S⁄R]) := hΩ
  have hU : Algebra.FormallyUnramified R S := (Algebra.formallyUnramified_iff R S).mpr
    (Module.FaithfullyFlat.lTensor_reflects_triviality S T _)
  exact RingHom.etale_algebraMap.mp (RingHom.Etale.iff_flat_and_formallyUnramified.mpr
    ⟨hFlat, RingHom.formallyUnramified_algebraMap.mpr hU, RingHom.finitePresentation_algebraMap.mpr inferInstance⟩)

end WP.AlgebraicGeometry
