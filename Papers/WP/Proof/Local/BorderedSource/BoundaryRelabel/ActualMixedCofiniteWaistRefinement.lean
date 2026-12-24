import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMixedCofiniteInteriorCuff
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualInternalCutRefinement

/-! Adjoin the original interior waist to a mixed cofinite completion,
keeping its original retained boundary cuts and principal chamber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CutNielsen WP.V5.Local.CutTree
open WP.V5.GenuineChildCut WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.ActualCutFibre
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut

section Peripheral

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
  {L : Fin n → ℝ} (rho : BorderedWP.MarkedRepresentation P L)

variable (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {m : ℕ} (κ : Fin m → Classes.Primitive l.group)
local notation "F" => orderedCut l.group κ

set_option maxHeartbeats 1400000 in
-- The original marked core and deck coercions elaborate together.
/-- The old principal chamber of the actual mixed marked group and the
new true interior waist belong to one genuine ordered cofinite cut. -/
theorem original_mixed_reference_cuff_refines_same_cofinite_parent_cut_of_peripheral
    (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
      (Ico 0 (Classes.length l.group (κ i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
    (z : ℍ) (hz : z ∈ FiniteCut.cutOpen l.group F) (q : PSL2)
    (hGroup : Deck (cutSurface Γ.val l F z) =
      (Deck (BorderedWP.markedImage rho)).map (MulAut.conj q).toMonoidHom)
    (a : PSLAxis R.val)
    (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period)) :
    ∃ (cut : Fin m → PSLAxis Γ.val) (c : Vertex Γ.val cut) (b : PSLAxis Γ.val),
      IsSimpleCut Γ.val cut ∧ prescribedNativeTuple Γ.val l cut = κ ∧
      Deck (componentSurface Γ.val cut c) =
        (Deck (BorderedWP.markedImage rho)).map (MulAut.conj q).toMonoidHom ∧
      range b.axis ⊆ componentRegion Γ.val cut c ∧
      (b.deck : PSL2) = q*rho.val.hom a.deck*q⁻¹ ∧
      IsSimpleCut Γ.val (Fin.snoc cut b) := by
  obtain ⟨b,hB,hIn,hDeck⟩ :=
    original_mixed_cuff_realizes_in_cofinite_parent_chamber_of_peripheral
      P rho Γ l κ hs hd z hz q hGroup a ha
  obtain ⟨cut,c,hS,hRec,hDom,hSurf⟩ :=
    native_cofinite_cut_surface_realizes_psl_component Γ l κ hs hd z hz
  have hc : FiniteCut.cutComponent l.group F z = componentRegion Γ.val cut c := by
    rw [←pieceDomain_interior_eq_component l.group F z hz,hDom]
    exact (Complement.Classical.cut_component_geometry Γ.val cut hS c).2
  have hBC : range b.axis ⊆ componentRegion Γ.val cut c := hc ▸ hIn
  have hBO : range b.axis ⊆ CutTree.cutOpen Γ.val cut := fun _ hp => (hBC hp).1
  exact ⟨cut,c,b,hS,hRec,hSurf ▸ hGroup,hBC,hDeck,
    original_append_internal_simple_cut Γ.val cut b hS hB hBO⟩

end Peripheral

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  {g n : ℕ} {h : WP.Stable g n} (S : ClassicalWPTypeSource SB g n h)
  {L : Fin n → ℝ} (rho : BorderedWP.MarkedRepresentation S.referencePeripheral L)

variable (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {m : ℕ} (κ : Fin m → Classes.Primitive l.group)
local notation "F" => orderedCut l.group κ

/-- The old principal chamber of the actual mixed marked group and the
new true interior waist belong to one genuine ordered cofinite cut. -/
theorem original_mixed_reference_cuff_refines_same_cofinite_parent_cut
    (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
      (Ico 0 (Classes.length l.group (κ i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
    (z : ℍ) (hz : z ∈ FiniteCut.cutOpen l.group F) (q : PSL2)
    (hGroup : Deck (cutSurface Γ.val l F z) =
      (Deck (BorderedWP.markedImage rho)).map (MulAut.conj q).toMonoidHom)
    (a : PSLAxis S.reference.val)
    (ha : InjOn (projection S.reference.val ∘ a.axis) (Ico 0 a.period)) :
    ∃ (cut : Fin m → PSLAxis Γ.val) (c : Vertex Γ.val cut) (b : PSLAxis Γ.val),
      IsSimpleCut Γ.val cut ∧ prescribedNativeTuple Γ.val l cut = κ ∧
      Deck (componentSurface Γ.val cut c) =
        (Deck (BorderedWP.markedImage rho)).map (MulAut.conj q).toMonoidHom ∧
      range b.axis ⊆ componentRegion Γ.val cut c ∧
      (b.deck : PSL2) = q*rho.val.hom a.deck*q⁻¹ ∧
      IsSimpleCut Γ.val (Fin.snoc cut b) :=
  original_mixed_reference_cuff_refines_same_cofinite_parent_cut_of_peripheral
    S.referencePeripheral rho Γ l κ hs hd z hz q hGroup a ha

#print axioms original_mixed_reference_cuff_refines_same_cofinite_parent_cut

end WP.V5.BoundaryRelabelProposal
