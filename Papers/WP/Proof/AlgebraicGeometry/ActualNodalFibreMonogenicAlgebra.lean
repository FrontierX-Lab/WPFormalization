import Papers.WP.Proof.AlgebraicGeometry.ActualNodalCurvilinearProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualLocalPrincipalFiniteFibrePowerBasis
import Papers.WP.Proof.AlgebraicGeometry.RelativeRationalPointResidue

/-! The literal closed residue-field algebras of the finite flat projection
of the original nodal curve have genuine power bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace
open WP.Geometry.GroundSections WP.Geometry.Prestable
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}}

private theorem principalFibreStalk_of_asFiber (f : X ⟶ Y)
    (h : ∀ x : X, IsClosed ({x} : Set X) →
      (maximalIdeal ((f.fiber (f x)).presheaf.stalk (f.asFiber x))).IsPrincipal)
    (x : X) (hx : IsClosed ({x} : Set X)) (y : Y) (hy : y = f x)
    (z : f.fiber y) (hz : f.fiberι y z = x) :
    (maximalIdeal ((f.fiber y).presheaf.stalk z)).IsPrincipal := by
  subst y
  have hz' : z = f.asFiber x :=
    (f.fiberι (f x)).isEmbedding.injective (hz.trans (f.fiberι_asFiber x).symm)
  exact hz'.symm ▸ h x hx

set_option maxHeartbeats 1900000 in
-- Compare original fibre stalks with their actual affine section-ring localizations.
/-- A closed scheme fibre of a genuine finite map has an original power
basis if its true local stalks are principal, over an algebraically
closed characteristic-zero residue field. -/
theorem actualFiniteClosedFibre_powerBasis (f : X ⟶ Y) [IsFinite f]
    (h : ∀ x : X, IsClosed ({x} : Set X) →
      (maximalIdeal ((f.fiber (f x)).presheaf.stalk (f.asFiber x))).IsPrincipal)
    (y : Y) (hy : IsClosed ({y} : Set Y)) [IsAlgClosed ↥(Y.residueField y)]
    [CharZero ↥(Y.residueField y)] :
    let k := Y.residueField y
    let F := f.fiber y
    letI : Algebra k Γ(F, ⊤) := groundAlgebra (K := k) (f.fiberToSpecResidueField y)
    Nonempty (PowerBasis k Γ(F, ⊤)) := by
  let k := Y.residueField y
  let F := f.fiber y
  let p := f.fiberToSpecResidueField y
  let ι := f.fiberι y
  let : IsClosedImmersion (Y.fromSpecResidueField y) :=
    isClosed_singleton_iff_isClosedImmersion.mp hy
  let : IsClosedImmersion ι := MorphismProperty.pullback_fst _ _ inferInstance
  let : IsFinite p := MorphismProperty.pullback_snd _ _ inferInstance
  let : IsAffine F := isAffine_of_isAffineHom p
  let A := Γ(F, ⊤)
  let : Algebra k A := groundAlgebra p
  let : Module.Finite k A := RingHom.Finite.comp p.finite_appTop
    (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso k).inv).surjective)
  let : IsArtinianRing A := IsArtinianRing.of_finite k A
  apply actualFiniteArtinianPowerBasis_of_localPrincipal
  intro i
  let r : PrimeSpectrum A := ⟨i.asIdeal, i.isMaximal.isPrime⟩
  let z := F.isoSpec.inv r
  let x := ι z
  have hr : IsClosed ({r} : Set (Spec A)) := (PrimeSpectrum.isClosed_singleton_iff_isMaximal r).mpr
    i.isMaximal
  have hzClosed : IsClosed ({z} : Set F) := by
    rw [← Set.image_singleton]
    exact F.isoSpec.inv.isClosedEmbedding.isClosedMap _ hr
  have hxClosed : IsClosed ({x} : Set X) := by
    rw [← Set.image_singleton]
    exact ι.isClosedEmbedding.isClosedMap _ hzClosed
  have hxy : y = f x := by
    have hf := congrArg (fun g : F ⟶ Y => g z) (f.fiber_fac y)
    change f x = Y.fromSpecResidueField y (p z) at hf
    exact (hf.trans (Y.fromSpecResidueField_apply y _)).symm
  obtain ⟨u, hu⟩ := principalFibreStalk_of_asFiber f h x hxClosed y hxy z rfl
  let e : (F.presheaf.stalk z) ≃+* Localization.AtPrime i.asIdeal :=
    ((asIso (F.isoSpec.inv.stalkMap r)) ≪≫ Spec.stalkIso A r).commRingCatIsoToRingEquiv
  refine ⟨e u, ?_⟩
  change maximalIdeal (Localization.AtPrime i.asIdeal) = Ideal.span {e u}
  rw [← map_ringEquiv_maximalIdeal e, hu, Ideal.map_span, Set.image_singleton]

set_option maxHeartbeats 1300000 in
-- The closed point of the original target line has its actual ground-field residue isomorphism.
/-- The actual finite flat nodal projection has monogenic algebras at
all original closed target fibres. -/
theorem exists_actualNodalFiniteFlatProjection_monogenicClosedFibres
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K] [IsReduced X] {genus : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q genus) :
    ∃ E : X ⟶ projectiveLine K, E ≫ lineStructureMorphism K = q ∧ IsFinite E ∧ Flat E ∧
      ∀ y : projectiveLine K, IsClosed ({y} : Set (projectiveLine K)) →
        let k := (projectiveLine K).residueField y
        letI : Algebra k Γ(E.fiber y, ⊤) :=
          groundAlgebra (K := k) (E.fiberToSpecResidueField y)
        Nonempty (PowerBasis k Γ(E.fiber y, ⊤)) := by
  obtain ⟨E, hE, hFin, hFlat, hStalk⟩ :=
    exists_actualNodalFiniteFlatProjection_curvilinearClosedFibres q F
  let : IsFinite E := hFin
  refine ⟨E, hE, hFin, hFlat, fun y hy => ?_⟩
  let p := lineStructureMorphism K
  let : IsProper p := WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let k := (projectiveLine K).residueField y
  let a := pointOfClosedPoint p y hy
  let y₀ := a (closedPoint K)
  have hy₀ : y₀ = y := pointOfClosedPoint_apply p y hy _
  have ha := groundRationalPoint_residue_bijective p a (pointOfClosedPoint_comp p y hy)
  change Function.Bijective ((residue ((projectiveLine K).presheaf.stalk y₀)).comp
    (groundStalkScalar p y₀)) at ha
  rw [hy₀] at ha
  let e : K ≃+* k := RingEquiv.ofBijective _ ha
  let : IsAlgClosed k := IsAlgClosed.of_ringEquiv K k e
  let : CharZero k := charZero_of_injective_ringHom (f := e.toRingHom) e.injective
  exact actualFiniteClosedFibre_powerBasis E hStalk y hy

end WP.AlgebraicGeometry.MarkedCurves
