import Papers.WP.Proof.AlgebraicGeometry.ActualProperCurveClopenScalarDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualClopenFlatProperFibres
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteMorphismFractionExtensionModel
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteDomainCoverOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarModelImageFieldFibres
import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-! Dense geometric connectedness rules out clopen separation on the
original geometric generic fibre of a flat proper family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev scalar (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

private theorem preconnected_iso_target {X Y : Scheme.{0}} (e : X ≅ Y)
    (h : PreconnectedSpace ↥X) : PreconnectedSpace ↥Y :=
  e.hom.homeomorph.surjective.denseRange.preconnectedSpace e.hom.continuous

private theorem finiteDomainClopen_disconnectedOpen {A B : Type}
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]
    (hAB : Function.Injective (algebraMap A B)) {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of A)) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (d : B) (hd : d ≠ 0)
    (h : ¬ PreconnectedSpace ↥(pullback (scalar B (Localization.Away d))
      (pullback.fst (scalar A B) p))) :
    ∃ U : (Spec (CommRingCat.of A)).Opens, (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ U ∧
      ∀ x ∈ U, ¬ GeometricallyConnected (p.fiberToSpecResidueField x) := by
  let D := Localization.Away d
  let q := scalar A B
  let s := scalar B D
  let v := s ≫ q
  let : IsDomain D := IsLocalization.Away.isDomain D hd
  let : IsFinite q := actualFiniteDomainAlgebra_SpecMap_isFinite A B
  let : Surjective q := actualFiniteDomainAlgebra_SpecMap_surjective A B hAB
  let : IsOpenImmersion s :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of B) d
  let U := actualProperCoverInsideOpen q s
  refine ⟨U, actualFiniteDomainCover_generic_mem_insideAway A B d hd, ?_⟩
  intro x hx hGeo
  obtain ⟨y, rfl⟩ := q.surjective x
  have hr : y ∈ Set.range s := by
    by_contra hn
    exact hx ⟨y, hn, rfl⟩
  obtain ⟨z, rfl⟩ := hr
  let pB := pullback.fst q p
  let pD := pullback.fst s pB
  let : IsProper pD := inferInstanceAs (IsProper (pullback.fst s (pullback.fst q p)))
  let : Flat pD := inferInstanceAs (Flat (pullback.fst s (pullback.fst q p)))
  let : LocallyOfFinitePresentation pD :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.fst s (pullback.fst q p)))
  obtain ⟨W, hW, hWn, hWc⟩ := exists_actualScheme_nontrivialClopen h
  have hn := actualClopenFlatProper_fieldFibre_not_preconnected pD W hW hWn hWc
    ((Spec (CommRingCat.of D)).fromSpecResidueField z)
  have H : IsPullback (pullback.snd s pB ≫ pullback.snd q p) pD p v :=
    ((IsPullback.of_hasPullback s pB).paste_vert (IsPullback.of_hasPullback q p)).flip
  let H' := isPullback_fiberToSpecResidueField_of_isPullback H z
  let hc : ConnectedSpace ↥(pD.fiber z) := hGeo.geometrically_connectedSpace _ _ _ H'
  let e := pullbackSymmetry ((Spec (CommRingCat.of D)).fromSpecResidueField z) pD
  exact hn ((e.hom.homeomorph.connectedSpace_iff.mpr hc).toPreconnectedSpace)

variable (A K L : Type) [CommRing A] [IsDomain A] [Field K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]

private theorem genericNonpreconnected_finiteExtension_disconnectedOpen [Module.Finite K L]
    {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of A)) [IsProper p] [Flat p]
    [LocallyOfFinitePresentation p] (h : ¬ PreconnectedSpace ↥(pullback (scalar A L) p)) :
    ∃ U : (Spec (CommRingCat.of A)).Opens, (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ U ∧
      ∀ x ∈ U, ¬ GeometricallyConnected (p.fiberToSpecResidueField x) := by
  obtain ⟨B, hB, hFrac⟩ := exists_actualFiniteDomain_fractionModel A K L
  let : IsFractionRing B L := hFrac
  let : Module.Finite A B := hB
  let q := scalar A B
  let pB := pullback.fst q p
  have h' : ¬ PreconnectedSpace ↥(pullback (scalar B L) pB) :=
    fun h₀ ↦ h (preconnected_iso_target (actualScalarFirstPullbackCompIso A B L p) h₀)
  obtain ⟨i, hn⟩ := exists_actualProperFractionLocalization_nonpreconnected B L pB h'
  have hAB : Function.Injective (algebraMap A B) := by
    intro x y hxy
    apply IsFractionRing.injective A K
    apply (algebraMap K L).injective
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact congrArg (algebraMap B L) hxy
  exact finiteDomainClopen_disconnectedOpen hAB p (fractionLocalizationDenominator B i.unop)
    (fractionLocalizationDenominator_ne_zero B i.unop) hn

set_option maxHeartbeats 370000 in
-- The intermediate coefficient field uses the literal proven finite field structure.
/-- A non-preconnected original algebraic generic fibre forces geometric
nonconnectedness on an actual nonempty open of the original base. -/
theorem exists_actualGenericNonpreconnected_disconnectedOpen [Algebra.IsAlgebraic K L]
    {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of A)) [IsProper p] [Flat p]
    [LocallyOfFinitePresentation p] (h : ¬ PreconnectedSpace ↥(pullback (scalar A L) p)) :
    ∃ U : (Spec (CommRingCat.of A)).Opens, (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ U ∧
      ∀ x ∈ U, ¬ GeometricallyConnected (p.fiberToSpecResidueField x) := by
  let pK := pullback.fst (scalar A K) p
  have h' : ¬ PreconnectedSpace ↥(pullback (scalar K L) pK) :=
    fun h₀ ↦ h (preconnected_iso_target (actualScalarFirstPullbackCompIso A K L p) h₀)
  obtain ⟨i, hFld, hFin, hK⟩ := exists_actualProperFiniteFieldExtension_nonpreconnected K L pK h'
  let B := affineFiniteCoefficientAlgebra K L i.unop
  let : Field B := hFld.toField
  let : Module.Finite K B := hFin
  let : Algebra A B := Algebra.compHom B (algebraMap A K)
  let : IsScalarTower A K B := IsScalarTower.of_algebraMap_eq' rfl
  have hB : ¬ PreconnectedSpace ↥(pullback (scalar A B) p) :=
    fun h₀ ↦ hK (preconnected_iso_target (actualScalarFirstPullbackCompIso A K B p).symm h₀)
  exact genericNonpreconnected_finiteExtension_disconnectedOpen A K B p hB

include K in
/-- Dense geometric connectedness of the actual residue fibres gives
preconnectedness of the original generic fibre over any algebraic extension. -/
theorem actualDenseGeometricConnected_preconnectedGenericFibre [Algebra.IsAlgebraic K L]
    {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of A)) [IsProper p] [Flat p]
    [LocallyOfFinitePresentation p]
    (hDense : Dense {x : Spec (CommRingCat.of A) |
      GeometricallyConnected (p.fiberToSpecResidueField x)}) :
    PreconnectedSpace ↥(pullback (scalar A L) p) := by
  by_contra h
  obtain ⟨U, hU, hN⟩ := exists_actualGenericNonpreconnected_disconnectedOpen A K L p h
  obtain ⟨x, hx, hxU⟩ := hDense.exists_mem_open U.isOpen ⟨_, hU⟩
  exact hN x hxU hx

include K in
/-- Dense actual geometrically connected residues also force the algebraic
generic fibre of the original proper flat family to be nonempty. -/
theorem actualDenseGeometricConnected_connectedGenericFibre [Algebra.IsAlgebraic K L]
    {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of A)) [IsProper p] [Flat p]
    [LocallyOfFinitePresentation p]
    (hDense : Dense {x : Spec (CommRingCat.of A) |
      GeometricallyConnected (p.fiberToSpecResidueField x)}) :
    ConnectedSpace ↥(pullback (scalar A L) p) := by
  have hPre := actualDenseGeometricConnected_preconnectedGenericFibre A K L p hDense
  have hSub : {x : Spec (CommRingCat.of A) | GeometricallyConnected (p.fiberToSpecResidueField x)} ⊆
      Set.range p := by
    intro x hx
    let : GeometricallyConnected (p.fiberToSpecResidueField x) := hx
    obtain ⟨z, _⟩ := (p.fiberToSpecResidueField x).surjective (IsLocalRing.closedPoint _)
    exact ⟨p.fiberι x z, by
      have hz : p.fiberι x z ∈ Set.range (p.fiberι x) := ⟨z, rfl⟩
      rw [p.range_fiberι x] at hz
      exact hz⟩
  have hRange : Set.range p = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hDense.closure_eq]
    exact closure_minimal hSub (p.isClosedMap.isClosed_range)
  let : Surjective p := ⟨Set.range_eq_univ.mp hRange⟩
  let a := scalar A L
  let p' := pullback.fst a p
  let : Surjective p' := inferInstanceAs (Surjective (pullback.fst a p))
  obtain ⟨z, _⟩ := p'.surjective (IsLocalRing.closedPoint L)
  exact { toPreconnectedSpace := hPre, toNonempty := ⟨z⟩ }

/-- The actual scalar model is geometrically connected at every point in
the original stable family's base image. -/
theorem actualStableScalarModel_geometricallyConnected_at_image
    {S T X : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily T g n)
    (q : T ⟶ S) (p : X ⟶ S) [IsProper p] (hp : HasActualNodalFieldFibres p)
    (E : F.prestable.curve ≅ pullback q p)
    (hE : E.hom ≫ pullback.fst q p = F.prestable.projection)
    (x : S) (hx : x ∈ Set.range q) : GeometricallyConnected (p.fiberToSpecResidueField x) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ u ↦ ?_⟩
  let y := S.fromSpecResidueField x
  have hu : (u ≫ y) (IsLocalRing.closedPoint K) ∈ Set.range q := by
    rw [Scheme.Hom.comp_apply, show u (IsLocalRing.closedPoint K) =
      IsLocalRing.closedPoint (S.residueField x) from Subsingleton.elim _ _]
    exact (S.fromSpecResidueField_apply x _).symm ▸ hx
  have h := (actualStableScalarModel_prestableFieldFibre_at_image F q p hp E hE (u ≫ y) hu).1
  exact (iteratedPullbackIso p y u).hom.homeomorph.connectedSpace_iff.mpr h

include K in
/-- For an injective original coefficient extension, the literal finite
proper flat nodal model of the original stable family has connected
geometric generic fibre over the supplied algebraic extension. -/
theorem actualStableScalarModel_connectedGenericFibre [Algebra.IsAlgebraic K L]
    {R : Type} [CommRing R] [Algebra A R] {X : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (hAR : Function.Injective (algebraMap A R)) (p : X ⟶ Spec (CommRingCat.of A))
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p] (hp : HasActualNodalFieldFibres p)
    (E : F.prestable.curve ≅ pullback (scalar A R) p)
    (hE : E.hom ≫ pullback.fst (scalar A R) p = F.prestable.projection) :
    ConnectedSpace ↥(pullback (scalar A L) p) := by
  let q := scalar A R
  have hDense : DenseRange q := by
    change DenseRange (PrimeSpectrum.comap (algebraMap A R))
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hAR]
    exact bot_le
  exact actualDenseGeometricConnected_connectedGenericFibre A K L p
    (hDense.mono (fun x hx ↦ actualStableScalarModel_geometricallyConnected_at_image
      F q p hp E hE x hx))

end WP.AlgebraicGeometry.MarkedCurves
