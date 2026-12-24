import Papers.WP.Proof.AlgebraicGeometry.ActualDenseGeometricConnectedGenericFibre
import Papers.WP.Proof.Geometry.Node.ProjectiveLineGlobalSections
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Artinian.Module
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Proper connected reduced geometric fibres have their original ground
constants as all global structure sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

/-- An integral reduced algebra over an algebraically closed field has
only the ground constants if its original spectrum is preconnected. -/
theorem actualIntegralAlgebra_constants_bijective_of_preconnected
    (K B : Type) [Field K] [IsAlgClosed K] [CommRing B] [Nontrivial B] [IsReduced B]
    [Algebra K B] [Algebra.IsIntegral K B] [PreconnectedSpace (PrimeSpectrum B)] :
    Function.Bijective (algebraMap K B) := by
  refine ⟨(algebraMap K B).injective, ?_⟩
  intro b
  let C := Algebra.adjoin K ({b} : Set B)
  let : IsReduced C := isReduced_of_injective C.val Subtype.val_injective
  let : Module.Finite K C := Algebra.finite_adjoin_simple_of_isIntegral
    (Algebra.IsIntegral.isIntegral (R := K) b)
  let : IsArtinianRing C := IsArtinianRing.of_finite K C
  let : Algebra.IsIntegral C B := Algebra.IsIntegral.tower_top K
  let : FaithfulSMul C B := (faithfulSMul_iff_algebraMap_injective C B).mpr Subtype.val_injective
  let f := PrimeSpectrum.comap (algebraMap C B)
  have hf : Function.Surjective f := Algebra.IsIntegral.comap_surjective C B
  let : PreconnectedSpace (PrimeSpectrum C) := hf.denseRange.preconnectedSpace
    (PrimeSpectrum.continuous_comap (algebraMap C B))
  let : DiscreteTopology (PrimeSpectrum C) := DiscreteTopology.of_finite_of_isClosed_singleton
    fun p ↦ (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mpr inferInstance
  let : Subsingleton (PrimeSpectrum C) := subsingleton_of_preconnected_totallyDisconnected
  have hField : IsField C := PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp inferInstance
  let : Field C := hField.toField
  let b' : C := ⟨b, Algebra.subset_adjoin (Set.mem_singleton b)⟩
  obtain ⟨a, ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := C)).surjective b'
  exact ⟨a, congrArg Subtype.val ha⟩

/-- The original ground-constant map of a proper, connected, reduced
scheme over the actual algebraically closed field is bijective. -/
theorem actualProperConnectedReduced_groundConstants_bijective {K : Type} [Field K]
    [IsAlgClosed K] {X : Scheme.{0}} [IsReduced X] [ConnectedSpace ↥X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] :
    Function.Bijective (GroundSections.constants q) := by
  let B : Type := Γ(X, ⊤)
  let : Algebra K B := GroundSections.groundAlgebra q
  have hInt : (GroundSections.constants q).hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed q
  let : Algebra.IsIntegral K B := ⟨hInt⟩
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : Nonempty (⊤ : X.Opens) := ⟨⟨Nonempty.some inferInstance, Opens.mem_top _⟩⟩
  let : Nontrivial B := inferInstanceAs (Nontrivial Γ(X, ⊤))
  let : IsReduced B := inferInstanceAs (IsReduced Γ(X, ⊤))
  have : UniversallyClosed (X.toSpecΓ ≫ Spec.map q.appTop) := by
    rw [← Scheme.toSpecΓ_naturality,
      MorphismProperty.cancel_right_of_respectsIso (P := @UniversallyClosed)]
    infer_instance
  let : UniversallyClosed X.toSpecΓ := .of_comp_of_isSeparated _ (Spec.map q.appTop)
  let : PreconnectedSpace (PrimeSpectrum B) :=
    X.toSpecΓ.surjective.denseRange.preconnectedSpace X.toSpecΓ.continuous
  exact actualIntegralAlgebra_constants_bijective_of_preconnected K B

variable (A K L : Type) [CommRing A] [IsDomain A] [Field K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]

include K in
/-- All global structure functions on the original geometric generic fibre
of the injective stable coefficient model are exactly the ground constants. -/
theorem actualStableScalarModel_generic_groundConstants [Algebra.IsAlgebraic K L] [IsAlgClosed L]
    {R : Type} [CommRing R] [Algebra A R] {X : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (hAR : Function.Injective (algebraMap A R)) (p : X ⟶ Spec (CommRingCat.of A))
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p] (hp : HasActualNodalFieldFibres p)
    (E : F.prestable.curve ≅ pullback (Spec.map (CommRingCat.ofHom (algebraMap A R))) p)
    (hE : E.hom ≫ pullback.fst _ _ = F.prestable.projection) :
    Function.Bijective (GroundSections.constants
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A L))) p)) := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap A L))
  let : GeometricallyReduced p := geometricallyReduced_of_actualNodalFieldFibres p hp
  let : IsReduced (pullback a p) :=
    GeometricallyReduced.geometrically_isReduced a _ _ (IsPullback.of_hasPullback a p).flip
  let : ConnectedSpace ↥(pullback a p) := actualStableScalarModel_connectedGenericFibre
    A K L F hAR p hp E hE
  exact actualProperConnectedReduced_groundConstants_bijective (pullback.fst a p)

end WP.AlgebraicGeometry.MarkedCurves
