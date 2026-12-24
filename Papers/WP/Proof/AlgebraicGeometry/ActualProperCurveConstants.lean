import Papers.WP.Proof.Geometry.Node.ProjectiveLineGlobalSections
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! Constants on a literal proper connected reduced curve with an actual section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1950000

open Algebra CategoryTheory AlgebraicGeometry
open WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry

/-- The genuine affine spectrum of the global sections of a connected
proper scheme is connected. -/
theorem actualProperGlobalSpectrum_connected {K : Type} [Field K] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] [ConnectedSpace X] :
    ConnectedSpace (PrimeSpectrum Γ(X, ⊤)) := by
  let : CompactSpace X := (quasiCompact_iff_compactSpace q).mp inferInstance
  have : UniversallyClosed (X.toSpecΓ ≫ Spec.map q.appTop) := by
    rw [← Scheme.toSpecΓ_naturality,
      MorphismProperty.cancel_right_of_respectsIso (P := @UniversallyClosed)]
    infer_instance
  let : UniversallyClosed X.toSpecΓ := UniversallyClosed.of_comp_of_isSeparated _ (Spec.map q.appTop)
  exact X.toSpecΓ.surjective.connectedSpace X.toSpecΓ.continuous

/-- A finite reduced field algebra with connected spectrum is itself a field. -/
theorem actualFiniteReducedConnectedAlgebra_isField {K A : Type} [Field K] [CommRing A]
    [Algebra K A] [Module.Finite K A] [_root_.IsReduced A] [ConnectedSpace (PrimeSpectrum A)] :
    IsField A := by
  let X := Spec (CommRingCat.of A)
  let : ConnectedSpace X := (inferInstance : ConnectedSpace (PrimeSpectrum A))
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  let : DiscreteTopology X := inferInstance
  let : Subsingleton X := ⟨fun x y => by
    have h : IsClopen ({x} : Set X) := ⟨isClosed_discrete _, isOpen_discrete _⟩
    have hy : y ∈ ({x} : Set X) := (h.eq_univ (Set.singleton_nonempty x)).symm ▸ Set.mem_univ y
    exact hy.symm⟩
  let : IrreducibleSpace X := (irreducibleSpace_def ↥X).mpr
    ⟨Set.univ_nonempty, (Set.subsingleton_univ_iff.mpr (inferInstance : Subsingleton X)).isPreirreducible⟩
  let : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  exact (Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv.toMulEquiv.isField
    (isField_of_isIntegral_of_subsingleton X)

/-- The actual constants of a connected reduced proper scheme with an
original rational point are exactly its original field. -/
theorem actualProperReducedConnected_constants {K : Type} [Field K] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] [ConnectedSpace X] [AlgebraicGeometry.IsReduced X]
    (m : Spec (CommRingCat.of K) ⟶ X) (hm : m ≫ q = 𝟙 _) :
    Function.Bijective (constants q) := by
  let A := Γ(X, ⊤)
  let : Algebra K A := groundAlgebra q
  let : Algebra.IsIntegral K A := by
    have h : (constants q).hom.IsIntegral := by
      apply RingHom.isIntegral_respectsIso.2 (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
      exact isIntegral_appTop_of_universallyClosed q
    exact algebraMap_isIntegral_iff.mp h
  have hm' (k : K) : evaluation m (constants q k) = k :=
    ConcreteCategory.congr_hom (constants_evaluation q m hm) k
  refine ⟨Function.LeftInverse.injective hm', ?_⟩
  intro s
  let D := Algebra.adjoin K ({s} : Set A)
  let : Module.Finite K D := Algebra.finite_adjoin_simple_of_isIntegral (Algebra.IsIntegral.isIntegral s)
  let : Algebra.IsIntegral D A := Algebra.IsIntegral.tower_top K
  let : ConnectedSpace (PrimeSpectrum A) := actualProperGlobalSpectrum_connected q
  let d := PrimeSpectrum.comap (algebraMap D A)
  have hSurj : Function.Surjective d := Algebra.IsIntegral.comap_surjective D A
  let : ConnectedSpace (PrimeSpectrum D) := hSurj.connectedSpace
    (PrimeSpectrum.continuous_comap (algebraMap D A))
  let : _root_.IsReduced D := isReduced_of_injective D.val.toRingHom Subtype.val_injective
  let : Field D := (actualFiniteReducedConnectedAlgebra_isField (K := K) (A := D)).toField
  let r : D →+* K := (evaluation m).hom.comp D.val.toRingHom
  let a : D := ⟨s, subset_adjoin (Set.mem_singleton s)⟩
  let k : K := evaluation m s
  refine ⟨k, ?_⟩
  have hInj : Function.Injective r := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra! hnz
    have hUnit : IsUnit x := isUnit_iff_ne_zero.mpr hnz
    have hZero : IsUnit (0 : K) := hx ▸ hUnit.map r
    exact not_isUnit_zero hZero
  have he : algebraMap K D k = a := by
    apply hInj
    change evaluation m (constants q k) = evaluation m s
    exact hm' k
  exact congrArg Subtype.val he

end WP.AlgebraicGeometry
