import Papers.WP.Proof.Local.BorderedSource.ReferenceMarkedOrbit
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.CuspCount
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.PeripheralCuspClassEquivalence
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsCatalogue.ParabolicPowers

/-! The actual positive-boundary marking sends a reference axial word to
an axial word of the same marked image. This identifies the genuine
geodesic class before any measured cut-chart argument. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier
open WP.V5.Local.CuspLabels (parabolic_not_axial)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.NativePantsCatalogue (primitive_parabolic_zpow)
open WP.V5.Spectral.MixedPeripheralProof (parabolic_conjugate)

/-- A nonperipheral reference axis remains genuinely axial under the same
original marked representation, even when peripheral words become cuffs. -/
theorem marked_reference_axis_is_axial
    {R : CofiniteSurfaceGroup} {k : ℕ} {P : PeripheralSystem R.val k} {L : Fin k → ℝ}
    (ρ : BorderedWP.MarkedRepresentation P L)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a : PSLAxis R.val) :
    IsAxial (markedReferenceDeckEquiv ρ a.deck : PSL2) := by
  let Γ := BorderedWP.markedImage ρ
  let e := markedReferenceDeckEquiv ρ
  change IsAxial (e a.deck : PSL2)
  have hAx : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  have hne : (e a.deck : PSL2) ≠ 1 := by
    intro h
    have he := e.injective ((Subtype.ext h).trans e.map_one.symm)
    exact axial_ne_one hAx (congrArg Subtype.val he)
  by_contra h
  have hPar := (parabolic_iff_not_axial_of_deck Γ _ (e a.deck).property hne).mpr h
  change IsParabolicPSL (ρ.val.hom a.deck) at hPar
  obtain ⟨j,d,n,_,hn,he⟩ := (ρ.property.cusps a.deck).mp hPar
  have hPow := primitive_parabolic_zpow R.val l (peripheralPrimitive R.val l P j) n hn
  have hPow' : IsParabolicPSL ((P.generator j : PSL2)^n) := by
    change IsParabolicPSL ((l.equivalence ((peripheralLift R.val l P j)^n) : Deck R.val) : PSL2) at hPow
    simpa only [map_zpow,peripheralLift_project,Subgroup.coe_zpow] using hPow
  have hOrig : IsParabolicPSL (a.deck : PSL2) := by
    rw [he,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_zpow]
    exact parabolic_conjugate (d : PSL2) _ hPow'
  exact (parabolic_not_axial hOrig) hAx

/-- The corresponding marked axis of the same nonperipheral reference
word represents a genuine primitive curve on the native bordered cap. -/
theorem marked_reference_axis_native_class
    {R : CofiniteSurfaceGroup} {k : ℕ} {P : PeripheralSystem R.val k} {L : Fin k → ℝ}
    (ρ : BorderedWP.MarkedRepresentation P L)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {B : WP.External.HyperbolicPacking.BorderedGeometry}
    (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ)) (a : PSLAxis R.val) :
    ∃ γ : B.curves.Primitive,
      pslConjugateOrInverse (primitiveReferenceWord ρ C γ) a.deck := by
  let e := markedReferenceDeckEquiv ρ
  obtain ⟨u,hU,τ,hτ,hMove⟩ := marked_reference_axis_is_axial ρ l a
  let d : PSLAxis (BorderedWP.markedImage ρ) := {
    deck := e a.deck
    axis := u
    isometry := hU
    period := τ
    period_pos := hτ
    translates := hMove
    primitive := fun b n hn hb => a.primitive (e.symm b) n hn (by
      apply e.injective
      simpa only [map_pow,MulEquiv.apply_symm_apply] using hb) }
  let γ := B.curves.classOf (C.markedAxisEquiv d)
  let b := C.markedAxisEquiv.symm (B.curves.representative γ)
  have hC : B.curves.classOf (C.markedAxisEquiv b) = B.curves.classOf (C.markedAxisEquiv d) := by
    rw [C.markedAxisEquiv.apply_symm_apply,B.curves.class_representative]
  obtain ⟨g,hg | hg⟩ := (C.marked_axis_class_eq_iff B.curves b d).mp hC
  · refine ⟨γ,e.symm g,Or.inl ?_⟩
    change a.deck = e.symm g * e.symm b.deck * (e.symm g)⁻¹
    have he := congrArg e.symm hg
    simpa only [d,map_mul,map_inv,MulEquiv.symm_apply_apply] using he
  · refine ⟨γ,e.symm g,Or.inr ?_⟩
    change a.deck = e.symm g * (e.symm b.deck)⁻¹ * (e.symm g)⁻¹
    have he := congrArg e.symm hg
    simpa only [d,map_mul,map_inv,MulEquiv.symm_apply_apply] using he

end WP.V5.Local.BorderedSource
