import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalGeodesicInteriorOrFrontier
import Papers.WP.Proof.Local.WeilPetersson.ActualLabelledFrickeCoreBoundary
import Papers.WP.Proof.Local.WeilPetersson.FrickeCoreCalibrationTargets
import Papers.WP.Proof.External.FiniteAreaFuchsianFiniteGeneration
import Papers.WP.Proof.Geometry.CofiniteDeckNoncyclic
import Papers.WP.Proof.Local.BorderedSource.MarkedReferenceStraightening

/-! A primitive reference cuff stays in the open original convex core
of any genuine mixed marked realization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.WeilPetersson
open WP.V5.Local.CoreCover WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.BasedCarrier
open WP.V5.Local.CuspLabels
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG
open WP.V5.Stage1 WP.V5.Stage1.CyclicMetric WP.V5.SignedWPPointGap

section Peripheral

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
  {L : Fin n → ℝ} (rho : BorderedWP.MarkedRepresentation P L)

local notation "Γ" => (BorderedWP.markedImage rho)
local notation "C" => coreDomain (Deck Γ)

set_option maxHeartbeats 1550000 in
-- The original marked core and deck coercions elaborate together.
/-- If the same actual core is read as a Klein-convex domain, an original
simple primitive reference cuff realizes an interior geodesic throughout. -/
theorem original_marked_reference_cuff_in_actual_core_interior_of_peripheral
    (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hKlein : Convex ℝ (klein '' C))
    (a₀ : PSLAxis R.val) (a : PSLAxis Γ)
    (hDeck : a.deck = markedReferenceDeckEquiv rho a₀.deck) :
    range a.axis ⊆ interior C := by
  have hRanc : ¬IsCyclic (Deck R.val) :=
    deck_not_isCyclic_of_finite_area R.val R.property.2
  have hRfg := finite_area_finitelyGenerated R.val R.property.2
  have hfg := markedImage_fg_of_reference P L rho hRfg
  have hnc := markedImage_noncyclic_of_reference P L rho hRanc
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  have hGeo := StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck Γ) l hfg hnc
  obtain ⟨B,e,hB⟩ := actual_labelled_fricke_core_boundary_of_peripheral P L rho hfg hnc l
  have hA : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  have hDomain : range a.axis ⊆ C := by
    rw [←axisSet_eq_range _ _ a.isometry _ a.period_pos a.translates]
    exact axisSet_subset_core (Deck Γ) a.deck a.deck.property hA
  rcases original_geodesic_interior_or_frontier C (coreDomain_closed (Deck Γ)) hKlein
    a.axis a.isometry hDomain
    with hInt | hF
  · exact hInt
  exfalso
  let c : BoundaryPrimitiveClass l.group C := ⟨Classes.classOf l.group (axisToNative Γ l a),by
    rw [Classes.trace_classOf]
    rintro _ ⟨p,hp,rfl⟩
    rw [←mem_preimage,preimage_frontier l.group C (FGCore.core_invariant (Deck Γ) l)]
    exact hF hp⟩
  obtain ⟨j,hj⟩ := nativeBoundaryPrimitive_surjective Γ l B hGeo.2.1 c
  let b := B.axis j
  let j₀ := e.symm j
  have hClass : Classes.classOf l.group (axisToNative Γ l b) =
      Classes.classOf l.group (axisToNative Γ l a) := congrArg Subtype.val hj
  obtain ⟨d,hd⟩ := (Classes.class_eq_iff l.group _ _).mp hClass
  let d' := axisDeckEquiv Γ l d
  have hRel : pslConjugateOrInverse b.deck a.deck := by
    refine ⟨d',?_⟩
    rcases hd with hd | hd
    · left
      have he := congrArg (axisDeckEquiv Γ l) hd
      simpa only [d',axisToNative,map_mul,map_inv,MulEquiv.apply_symm_apply] using he
    · right
      have he := congrArg (axisDeckEquiv Γ l) hd
      simpa only [d',axisToNative,map_mul,map_inv,MulEquiv.apply_symm_apply] using he
  let b₀ := markedReferenceDeckEquiv rho (P.generator j₀.val)
  have hBRel : pslConjugateOrInverse b₀ b.deck := by
    obtain ⟨q,hq⟩ := (hB j₀).2
    have he : e j₀ = j := e.apply_symm_apply j
    rw [he] at hq
    refine ⟨q,?_⟩
    rcases hq with hq | hq
    · exact Or.inl (Subtype.ext hq)
    · exact Or.inr (Subtype.ext hq)
  have hRel' := pslConjugateOrInverse_equivalence.trans hBRel hRel
  obtain ⟨q,hq⟩ := hRel'
  let q₀ := (markedReferenceDeckEquiv rho).symm q
  have hq₀ : markedReferenceDeckEquiv rho q₀ = q := MulEquiv.apply_symm_apply _ _
  have hRef : pslConjugateOrInverse (P.generator j₀.val) a₀.deck := by
    refine ⟨q₀,?_⟩
    rcases hq with hq | hq
    · left
      apply (markedReferenceDeckEquiv rho).injective
      rw [←hDeck,map_mul,map_mul,map_inv,hq₀]
      exact hq
    · right
      apply (markedReferenceDeckEquiv rho).injective
      rw [←hDeck,map_mul,map_mul,map_inv,map_inv,hq₀]
      exact hq
  have hAx₀ : IsAxial (a₀.deck : PSL2) :=
    ⟨a₀.axis,a₀.isometry,a₀.period,a₀.period_pos,a₀.translates⟩
  have hPar := P.parabolic j₀.val
  obtain ⟨d₀,hD | hD⟩ := hRef
  · rw [hD,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv] at hAx₀
    have hp := isAxial_conjugate hAx₀ (d₀ : PSL2)⁻¹
    exact (parabolic_not_axial hPar) (by convert hp using 1; group)
  · rw [hD,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_inv] at hAx₀
    have hp := isAxial_inv (isAxial_conjugate hAx₀ (d₀ : PSL2)⁻¹)
    exact (parabolic_not_axial hPar) (by convert hp using 1; group)

end Peripheral

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  {g n : ℕ} {h : WP.Stable g n} (S : ClassicalWPTypeSource SB g n h)

variable {L : Fin n → ℝ} (rho : BorderedWP.MarkedRepresentation S.referencePeripheral L)

local notation "Γ" => (BorderedWP.markedImage rho)
local notation "C" => coreDomain (Deck Γ)

/-- If the same actual core is read as a Klein-convex domain, an original
simple primitive reference cuff realizes an interior geodesic throughout. -/
theorem original_marked_reference_cuff_in_actual_core_interior
    (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hKlein : Convex ℝ (klein '' C))
    (a₀ : PSLAxis S.reference.val) (a : PSLAxis Γ)
    (hDeck : a.deck = markedReferenceDeckEquiv rho a₀.deck) :
    range a.axis ⊆ interior C :=
  original_marked_reference_cuff_in_actual_core_interior_of_peripheral
    S.referencePeripheral rho l hKlein a₀ a hDeck

#print axioms original_marked_reference_cuff_in_actual_core_interior

end WP.V5.BoundaryRelabelProposal
