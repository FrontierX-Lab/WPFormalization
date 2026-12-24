import Papers.WP.Proof.Tight.JointCuspShore
import Papers.WP.Proof.Local.CoreEndsDictionary.BoundaryLabels
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.CoreInvariance
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.GeodesicBoundary
import Papers.WP.Proof.Geometry.ActualCorePrimitiveGeometry.Spectrum
import Papers.WP.Proof.Spectral.CriticalMatching.FiniteCutPantsModel.LiftedCoreArea
import Papers.WP.Proof.Geometry.CoherentSL.Chosen

/-! Finiteness and attainment in a physical singleton orbit.
Use the finite-core primitive catalogue on the actual marked quotient,
transporting by precomposition before comparing native axial classes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut.CuspMinimum

open WP WP.External WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CoreMarking WP.V5.Local.FN WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CuspLabels (parabolic_not_axial)
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  {M : GeometricMarkingGroup P}
  (B : BorderedWP.InversePrecompositionAction P L M) (ρ : BorderedWP.MarkedRepresentation P L)
  (a : PSLAxis R.val)

include B in
lemma axial (d : M.geometricAut) : IsAxial (ρ.val.hom (d.val a.deck)) := by
  let σ : BorderedWP.MarkedRepresentation P L :=
    ⟨BorderedWP.precompose P L d⁻¹ ρ, B.admissible d⁻¹ ρ⟩
  change IsAxial (σ.val.hom a.deck)
  have href : IsAxial (a.deck : PSL2) :=
    ⟨a.axis, a.isometry, a.period, a.period_pos, a.translates⟩
  have hne : σ.val.hom a.deck ≠ 1 := by
    intro h
    have he := σ.property.faithful (h.trans σ.val.hom.map_one.symm)
    exact axial_ne_one href (congrArg Subtype.val he)
  by_contra h
  have hp := (parabolic_iff_not_axial_of_deck (BorderedWP.markedImage σ) _
    (show σ.val.hom a.deck ∈ σ.val.hom.range from ⟨a.deck, rfl⟩) hne).mpr h
  obtain ⟨i, b, m, _, hm, he⟩ := (σ.property.cusps a.deck).mp hp
  exact parabolic_not_axial ((P.complete a.deck).mpr ⟨i,b,m,hm,he⟩) href

include B in
theorem orbit_axis (w : ReferenceWordOrbit M a.deck) :
    ∃ y : PSLAxis (BorderedWP.markedImage ρ),
      referenceUnorientedWord ((markedReferenceDeckEquiv ρ).symm y.deck) = w.val ∧
      y.period = referenceWordLength ρ w.val := by
  rcases w with ⟨_, d, rfl⟩
  let e := d.val.trans (markedReferenceDeckEquiv ρ)
  obtain ⟨f, hf, t, ht, hm⟩ := axial B ρ a d
  let y : PSLAxis (BorderedWP.markedImage ρ) := {
    deck := e a.deck
    axis := f
    isometry := hf
    period := t
    period_pos := ht
    translates := hm
    primitive := fun b m h h' => a.primitive (e.symm b) m h (by
      rw [← map_pow, h', MulEquiv.symm_apply_apply]) }
  refine ⟨y, ?_, psl_period_eq_translationLength _ f hf t ht hm⟩
  change referenceUnorientedWord
    ((markedReferenceDeckEquiv ρ).symm (markedReferenceDeckEquiv ρ (d.val a.deck))) = _
  rw [MulEquiv.symm_apply_apply]

lemma native_eq (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [IsCancelSMul l.group ℍ]
    (u v : PSLAxis Γ)
    (h : Classes.classOf l.group (axisToNative Γ l u) =
      Classes.classOf l.group (axisToNative Γ l v)) :
    pslConjugateOrInverse u.deck v.deck := by
  let e := axisDeckEquiv Γ l
  rcases (Classes.class_eq_iff l.group _ _).mp h with ⟨d, h | h⟩
  · refine ⟨e d, Or.inl ?_⟩
    simpa only [axisToNative, e, map_mul, map_inv, MulEquiv.apply_symm_apply] using congrArg e h
  · refine ⟨e d, Or.inr ?_⟩
    simpa only [axisToNative, e, map_mul, map_inv, MulEquiv.apply_symm_apply] using congrArg e h

include B in
theorem finite (A : ℝ) :
    Set.Finite {w : ReferenceWordOrbit M a.deck | referenceWordLength ρ w.val ≤ A} := by
  classical
  let Γ := BorderedWP.markedImage ρ
  let l := surfaceLift Γ
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let C := CoreCover.coreDomain (Deck Γ)
  have hInterior : (interior C).Nonempty := ρ.property.core_interior_nonempty
  have hGeo := CoreCover.coreDomain_locallyGeodesicBoundary_of_nonempty_interior
    (Deck Γ) hInterior
  have hArea : OrbitSurface.area l.group (imageDomain l.group C) ≠ ⊤ :=
    (FiniteCutPantsModel.lifted_core_area_eq Γ l).symm.trans_ne ρ.property.core_finite
  obtain ⟨o, ho⟩ := hInterior
  let short := CoreCatalogue.shortClasses l.group C (FGCore.core_invariant (Deck Γ) l)
    (CoreCover.coreDomain_closed (Deck Γ)) (CoreCover.coreDomain_convex (Deck Γ))
    hGeo o ho hArea A
  have hShort (q : Classes.Primitive l.group) : q ∈ short ↔ Classes.length l.group q ≤ A :=
    CoreCatalogue.mem_shortClasses l.group C (FGCore.core_invariant (Deck Γ) l)
      (CoreCover.coreDomain_closed (Deck Γ)) (CoreCover.coreDomain_convex (Deck Γ))
      hGeo o ho hArea A q
  choose y hy ht using orbit_axis B ρ a
  let c := fun w => Classes.classOf l.group (axisToNative Γ l (y w))
  have hi : Injective c := by
    intro u v h
    have hrel := native_eq Γ l (y u) (y v) h
    let q := (markedReferenceDeckEquiv ρ).symm
    apply Subtype.ext
    rw [← hy, ← hy]
    apply Quot.sound
    rcases hrel with ⟨b, h | h⟩
    · exact ⟨q b, Or.inl (by rw [h, map_mul, map_mul, map_inv])⟩
    · exact ⟨q b, Or.inr (by rw [h, map_mul, map_mul, map_inv, map_inv])⟩
  apply (short.finite_toSet.preimage hi.injOn).subset
  intro w hw
  apply (hShort (c w)).mpr
  exact (Classes.period_class l.group (axisToNative Γ l (y w))).trans_le ((ht w).trans_le hw)

end WP.V5.GenuineChildCut.CuspMinimum
end
