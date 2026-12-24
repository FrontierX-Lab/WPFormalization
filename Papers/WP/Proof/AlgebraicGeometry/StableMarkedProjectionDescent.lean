import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian

/-! The morphism properties of the actual total-space projection descend
along the faithfully flat covers used for marked prestable families. -/


noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Limits MorphismProperty TensorProduct
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem flat_ringHom_codescendsAlong :
    RingHom.CodescendsAlong RingHom.Flat RingHom.FaithfullyFlat := by
  apply RingHom.CodescendsAlong.mk _ RingHom.Flat.respectsIso
  introv h hTensor
  rw [RingHom.faithfullyFlat_algebraMap_iff] at h
  rw [RingHom.flat_algebraMap_iff] at hTensor ⊢
  exact (Module.Flat.iff_flat_tensorProduct R T S).mp hTensor

/-- With the original total scheme already descended, flatness of its
actual projection is detected on a faithfully flat cover of finite presentation. -/
theorem flat_projection_of_fppf_pullback {X S T : Scheme.{0}} (p : X ⟶ S) (u : T ⟶ S)
    [Surjective u] [Flat u] [LocallyOfFinitePresentation u] [Flat (pullback.snd p u)] :
    Flat p := by
  have fpqc : DescendsAlong (@Flat : MorphismProperty Scheme.{0})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
    HasRingHomProperty.descendsAlong_flat flat_ringHom_codescendsAlong
  have fppf : DescendsAlong (@Flat : MorphismProperty Scheme.{0})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    @instDescendsAlongSchemeMinMorphismPropertySurjectiveFlatLocallyOfFinitePresentationOfQuasiCompactOfIsZariskiLocalAtTarget
      @Flat fpqc (HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Flat) (Q := RingHom.Flat))
  exact fppf.of_isPullback (IsPullback.of_hasPullback p u).flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ inferInstance

private theorem closedImmersion_eq_mono_inf_universallyClosed_inf_locallyOfFiniteType :
    @IsClosedImmersion =
      (monomorphisms Scheme.{0} ⊓ @UniversallyClosed) ⊓ @LocallyOfFiniteType := by
  ext X Y f
  rw [IsClosedImmersion.iff_isProper_and_mono]
  constructor
  · rintro ⟨hp, hm⟩
    exact ⟨⟨hm, hp.toUniversallyClosed⟩, hp.toLocallyOfFiniteType⟩
  · rintro ⟨⟨hm, hc⟩, hf⟩
    have : Mono f := hm
    exact ⟨(isProper_iff f).2 ⟨inferInstance, hc, hf⟩, hm⟩

set_option maxSynthPendingDepth 8 in
/-- The original total-space projection is proper if its actual pullback
through the faithfully flat cover is proper. -/
theorem proper_projection_of_fppf_pullback {X S T : Scheme.{0}} (p : X ⟶ S) (u : T ⟶ S)
    [Surjective u] [Flat u] [LocallyOfFinitePresentation u] [IsProper (pullback.snd p u)] :
    IsProper p := by
  let cover : MorphismProperty Scheme.{0} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have coverBaseChange : cover.IsStableUnderBaseChange :=
    @IsStableUnderBaseChange.inf _ _ _ _
      (@IsStableUnderBaseChange.inf _ _ _ _
        Surjective.instIsStableUnderBaseChangeScheme Flat.isStableUnderBaseChange)
      quasiCompact_isStableUnderBaseChange
  have monoDescends : DescendsAlong (monomorphisms Scheme.{0}) cover := by
    rw [← diagonal_isomorphisms]
    exact @instDescendsAlongDiagonalOfRespectsIsoOfIsStableUnderBaseChange
      _ _ _ _ _ descendsAlong_isomorphisms_surjective_inf_flat_inf_quasicompact
      inferInstance coverBaseChange
  have universalClosedDescends : DescendsAlong (@UniversallyClosed) cover :=
    descendsAlong_universallyClosed_surjective_inf_flat_inf_quasicompact
  have finiteTypeDescends : DescendsAlong (@LocallyOfFiniteType) cover :=
    HasRingHomProperty.descendsAlong_flat RingHom.FiniteType.codescendsAlong_faithfullyFlat
  have closedImmersionDescends : DescendsAlong (@IsClosedImmersion) cover := by
    rw [closedImmersion_eq_mono_inf_universallyClosed_inf_locallyOfFiniteType]
    exact @DescendsAlong.inf _ _ _ _ _
      (@DescendsAlong.inf _ _ _ _ _ monoDescends universalClosedDescends) finiteTypeDescends
  have separatedDescends : DescendsAlong (@IsSeparated) cover := by
    rw [IsSeparated.isSeparated_eq_diagonal_isClosedImmersion]
    exact @instDescendsAlongDiagonalOfRespectsIsoOfIsStableUnderBaseChange
      _ _ _ _ _ closedImmersionDescends inferInstance coverBaseChange
  have properDescends : DescendsAlong (@IsProper) cover := by
    rw [isProper_eq]
    exact @DescendsAlong.inf _ _ _ _ _
      (@DescendsAlong.inf _ _ _ _ _ separatedDescends universalClosedDescends) finiteTypeDescends
  have fppf : DescendsAlong (@IsProper : MorphismProperty Scheme.{0})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    @instDescendsAlongSchemeMinMorphismPropertySurjectiveFlatLocallyOfFinitePresentationOfQuasiCompactOfIsZariskiLocalAtTarget
      @IsProper properDescends inferInstance
  exact fppf.of_isPullback (IsPullback.of_hasPullback p u).flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ inferInstance

/-- Connectedness and reducedness of all field-valued fibres can be checked
on a cover, including points over non-algebraically-closed fields. -/
theorem geometric_projection_of_surjective_pullback {X S T : Scheme.{0}}
    (p : X ⟶ S) [Flat p] (u : T ⟶ S) [Surjective u]
    [GeometricallyConnected (pullback.snd p u)] [GeometricallyReduced (pullback.snd p u)] :
    GeometricallyConnected p ∧ GeometricallyReduced p := by
  have hFibre (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S) :
      ConnectedSpace ↥(pullback p y) ∧ IsReduced (pullback p y) := by
    let Y := pullback u y
    let q := pullback.snd u y
    obtain ⟨x, _⟩ := q.surjective (IsLocalRing.closedPoint K)
    let E := Y.residueField x
    let v := Y.fromSpecResidueField x
    let z : Spec (CommRingCat.of E) ⟶ T := v ≫ pullback.fst u y
    let η : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of K) := v ≫ q
    have hComp : z ≫ u = η ≫ y := by
      simp only [z, η, q, Category.assoc, pullback.condition]
    let i : pullback (pullback.snd p u) z ≅ pullback (pullback.snd p y) η :=
      iteratedPullbackIso p u z ≪≫ pullback.congrHom rfl hComp ≪≫ (iteratedPullbackIso p y η).symm
    have : Surjective η := ⟨fun w => ⟨IsLocalRing.closedPoint E, Subsingleton.elim _ _⟩⟩
    have : QuasiCompact η := by
      obtain ⟨f, hf⟩ := Spec.map_surjective η
      rw [← hf]
      infer_instance
    have : IsSchemeTheoreticallyDominant η := IsSchemeTheoreticallyDominant.of_isDominant η
    have hC : ConnectedSpace ↥(pullback (pullback.snd p u) z) :=
      pullback_of_geometrically
        (GeometricallyConnected.geometrically_connectedSpace (f := pullback.snd p u)) E z
    have hR : IsReduced (pullback (pullback.snd p u) z) :=
      pullback_of_geometrically
        (GeometricallyReduced.geometrically_isReduced (f := pullback.snd p u)) E z
    let Q := pullback.fst (pullback.snd p y) η
    have : ConnectedSpace ↥(pullback (pullback.snd p y) η) :=
      i.hom.homeomorph.connectedSpace_iff.mp hC
    have : IsReduced (pullback (pullback.snd p y) η) :=
      isReduced_of_isOpenImmersion (f := i.inv)
    exact ⟨Q.surjective.connectedSpace Q.continuous, IsSchemeTheoreticallyDominant.isReduced Q⟩
  refine ⟨⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩,
    ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩⟩
  · exact fun K _ y => (hFibre K y).1
  · exact fun K _ y => (hFibre K y).2

/-- Finite presentation of the original projection descends along the actual fppf cover. -/
theorem finitePresentation_projection_of_fppf_pullback {X S T : Scheme.{0}}
    (p : X ⟶ S) (u : T ⟶ S) [Surjective u] [Flat u] [LocallyOfFinitePresentation u]
    [LocallyOfFinitePresentation (pullback.snd p u)] :
    LocallyOfFinitePresentation p := by
  have fpqc : DescendsAlong (@LocallyOfFinitePresentation : MorphismProperty Scheme.{0})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
    HasRingHomProperty.descendsAlong_flat RingHom.FinitePresentation.codescendsAlong_faithfullyFlat
  have fppf : DescendsAlong (@LocallyOfFinitePresentation : MorphismProperty Scheme.{0})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    @instDescendsAlongSchemeMinMorphismPropertySurjectiveFlatLocallyOfFinitePresentationOfQuasiCompactOfIsZariskiLocalAtTarget
      @LocallyOfFinitePresentation fpqc inferInstance
  exact fppf.of_isPullback (IsPullback.of_hasPullback p u).flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ inferInstance

/-- The proper, flat, finitely presented, geometrically connected and geometrically
reduced projection properties hold for the original scheme as soon as they hold
on its actual pullback by the fppf cover. -/
theorem prestableProjectionProperties_descend_fppf {X S T : Scheme.{0}}
    (p : X ⟶ S) (u : T ⟶ S) [Surjective u] [Flat u] [LocallyOfFinitePresentation u]
    [IsProper (pullback.snd p u)] [Flat (pullback.snd p u)]
    [LocallyOfFinitePresentation (pullback.snd p u)]
    [GeometricallyConnected (pullback.snd p u)] [GeometricallyReduced (pullback.snd p u)] :
    IsProper p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧
      GeometricallyConnected p ∧ GeometricallyReduced p := by
  have : Flat p := flat_projection_of_fppf_pullback p u
  exact ⟨proper_projection_of_fppf_pullback p u, this,
    finitePresentation_projection_of_fppf_pullback p u, geometric_projection_of_surjective_pullback p u⟩

end WP.AlgebraicGeometry.MarkedCurves
