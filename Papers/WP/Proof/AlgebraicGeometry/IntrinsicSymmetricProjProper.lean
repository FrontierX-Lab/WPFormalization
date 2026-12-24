import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIncidenceIntrinsicProj
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! Intrinsic module projectivization is proper over its original affine base for finite modules. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open AlgebraicGeometry CategoryTheory WP.Geometry

namespace WP.AlgebraicGeometry

variable (R M : Type) [CommRing R] [AddCommMonoid M] [Module R M]

private abbrev Q := SymmetricPresentation R M
private abbrev G := symmetricPresentationGrading R M

local instance intrinsicProperGrading : GradedAlgebra (G R M) := symmetricPresentation_gradedAlgebra R M

/-- Degree zero is exactly the original coefficient ring in the intrinsic symmetric presentation. -/
theorem symmetricPresentation_degreeZero_bijective :
    Function.Bijective (algebraMap R (G R M 0)) := by
  constructor
  · intro a b hab
    apply (SymmetricAlgebra.algebraMap_leftInverse (R := R) M).injective
    have h := congrArg (fun x : G R M 0 => (symmetricPresentationEquiv R M).symm x.val) hab
    change (symmetricPresentationEquiv R M).symm (algebraMap R (Q R M) a) =
      (symmetricPresentationEquiv R M).symm (algebraMap R (Q R M) b) at h
    simpa only [AlgEquiv.commutes] using h
  · intro x
    have h₀ : G R M 0 = (1 : Submodule R (Q R M)) :=
      (polynomialQuotient_component_pow (symmetricLinearityIdeal R M) 0).trans (Submodule.pow_zero _)
    have hx : x.val ∈ (1 : Submodule R (Q R M)) := h₀ ▸ x.property
    obtain ⟨a, ha⟩ := Submodule.mem_one.mp hx
    exact ⟨a, Subtype.ext ha⟩

private theorem symmetricAlgebra_adjoin_generators :
    Algebra.adjoin R (Set.range (SymmetricAlgebra.ι R M)) = ⊤ := by
  apply eq_top_iff.mpr
  intro x hx
  clear hx
  induction x using SymmetricAlgebra.induction with
  | algebraMap r => exact (Algebra.adjoin R _).algebraMap_mem r
  | ι x => exact Algebra.subset_adjoin (Set.mem_range_self x)
  | mul _ _ hx hy => exact (Algebra.adjoin R _).mul_mem hx hy
  | add _ _ hx hy => exact (Algebra.adjoin R _).add_mem hx hy

/-- A finite original module gives a finite type symmetric algebra over the original affine ring. -/
theorem intrinsicSymmetricAlgebra_finiteType [Module.Finite R M] :
    Algebra.FiniteType R (SymmetricAlgebra R M) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  let g := SymmetricAlgebra.ι R M
  let T := Algebra.adjoin R (↑(s.image g) : Set (SymmetricAlgebra R M))
  refine ⟨⟨s.image g, ?_⟩⟩
  change T = ⊤
  rw [← symmetricAlgebra_adjoin_generators R M]
  refine le_antisymm (Algebra.adjoin_mono ?_) (Algebra.adjoin_le_iff.mpr ?_)
  · intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact Set.mem_range_self x
  · rintro _ ⟨x, rfl⟩
    have hX : x ∈ Submodule.span R (↑s : Set M) := hs.symm ▸ Submodule.mem_top
    induction hX using Submodule.span_induction with
    | mem y hy => exact Algebra.subset_adjoin (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    | zero => rw [map_zero]; exact T.zero_mem
    | add _ _ _ _ ha hb => rw [map_add]; exact T.add_mem ha hb
    | smul a _ _ hy => rw [map_smul]; exact T.toSubmodule.smul_mem a hy

/-- The actual projectivization of a finite original module is proper over its affine base. -/
theorem intrinsicSymmetricProj_toBase_isProper [Module.Finite R M] :
    IsProper (intrinsicSymmetricProj_toBase R M) := by
  let : Algebra.FiniteType R (SymmetricAlgebra R M) := intrinsicSymmetricAlgebra_finiteType R M
  let : Algebra.FiniteType R (Q R M) :=
    Algebra.FiniteType.of_surjective (symmetricPresentationEquiv R M).toAlgHom (symmetricPresentationEquiv R M).surjective
  let : Algebra.FiniteType (G R M 0) (Q R M) := by
    apply RingHom.finiteType_algebraMap.mp
    have h : ((algebraMap (G R M 0) (Q R M)).comp (algebraMap R (G R M 0))).FiniteType := by
      change (algebraMap R (Q R M)).FiniteType
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    exact RingHom.FiniteType.of_comp_finiteType h
  let : IsProper (Proj.toSpecZero (G R M)) := inferInstance
  let : IsIso (Spec.map (CommRingCat.ofHom (algebraMap R (G R M 0)))) :=
    isIso_SpecMap_iff.mpr (symmetricPresentation_degreeZero_bijective R M)
  change IsProper (Proj.toSpecZero (G R M) ≫ Spec.map (CommRingCat.ofHom (algebraMap R (G R M 0))))
  infer_instance

end WP.AlgebraicGeometry
