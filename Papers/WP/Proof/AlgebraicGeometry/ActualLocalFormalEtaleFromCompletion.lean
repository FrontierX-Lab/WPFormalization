import Papers.WP.Proof.AlgebraicGeometry.ActualLocalFlatnessFromCompletion
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Unramified.LocalRing

/-! For actual essentially finitely presented local models, the original
completion comparison gives the formal étale criterion on the original map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion IsLocalRing
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R S P : Type} [CommRing R] [CommRing S] [CommRing P]
    [Algebra R S] [Algebra R P] [Algebra P S] [IsScalarTower R P S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S]
    [Algebra.FinitePresentation R P]
    [Algebra.IsSeparable (ResidueField R) (ResidueField S)]

set_option maxRecDepth 3800 in
set_option maxHeartbeats 3500000 in
-- Pass through the actual residue tensor of the original flat local map.
/-- The original essentially finitely presented local map is formally étale when
its maximal-adic completion is an isomorphism and its residue extension is separable. -/
theorem actualLocalFormallyEtaleFromCompletion (M : Submonoid P) [IsLocalization M S]
    (h : Function.Bijective (adicCompletionMap_of_map_le (algebraMap R S) (maximalIdeal R)
      (maximalIdeal S) (map_maximalIdeal_le (algebraMap R S)))) :
    Algebra.FormallyEtale R S := by
  obtain ⟨hFlat, hMax⟩ := actualLocalFlatnessFromCompletion h
  let _ : Module.Flat R S := hFlat
  let _ : Algebra.FormallyUnramified R S := Algebra.FormallyUnramified.of_map_maximalIdeal hMax
  let e₀ : (S ⧸ (maximalIdeal R).map (algebraMap R S)) ≃ₐ[R] ResidueField S :=
    { __ := Ideal.quotEquivOfEq hMax
      commutes' := fun _ => rfl }
  let _ : Algebra (R ⧸ maximalIdeal R) (ResidueField S) :=
    inferInstanceAs (Algebra (ResidueField R) (ResidueField S))
  let _ : IsScalarTower R (R ⧸ maximalIdeal R) (ResidueField S) :=
    inferInstanceAs (IsScalarTower R (ResidueField R) (ResidueField S))
  let e := AlgEquiv.extendScalarsOfSurjective
    (R := R) (S := R ⧸ maximalIdeal R) Ideal.Quotient.mk_surjective e₀
  let E := e.symm.trans (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S (maximalIdeal R))
  let _ : Algebra.FormallyEtale (ResidueField R) (ResidueField S) :=
    Algebra.FormallyEtale.of_isSeparable (ResidueField R) (ResidueField S)
  let _ : Algebra.FormallySmooth (ResidueField R) ((ResidueField R) ⊗[R] S) :=
    Algebra.FormallySmooth.of_equiv E
  let _ : Algebra.FormallySmooth R S :=
    Algebra.FormallySmooth.of_formallySmooth_residueField_tensor M
  exact Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth

end WP.AlgebraicGeometry
