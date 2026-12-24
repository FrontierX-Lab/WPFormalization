import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeCofiniteMixedCutCore
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualInteriorCuffParent
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedCoreInteriorCuff
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPhysicalTwistUniqueness
import Papers.WP.Proof.Local.GenuineCutModuli.MarkedReferenceTupleGeometry

/-! The original marked cuff word of a literal mixed chamber is a true
interior simple primitive axis in its same cofinite completion. -/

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
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

private theorem axis_cast_boundary {R S : SurfaceGroup} (h : R = S) (a : PSLAxis R) :
    let b : PSLAxis S := h ▸ a
    b.axis = a.axis ∧ b.period = a.period ∧ (b.deck : PSL2) = (a.deck : PSL2) := by
  cases h
  exact ⟨rfl,rfl,rfl⟩

private theorem axis_cast_simple {R S : SurfaceGroup} (h : R = S) (a : PSLAxis R)
    (ha : InjOn (projection R ∘ a.axis) (Ico 0 a.period)) :
    let b : PSLAxis S := h ▸ a
    InjOn (projection S ∘ b.axis) (Ico 0 b.period) := by
  cases h
  exact ha

section Peripheral

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
  {L : Fin n → ℝ} (rho : BorderedWP.MarkedRepresentation P L)

variable (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {m : ℕ} (κ : Fin m → Classes.Primitive l.group)
local notation "F" => orderedCut l.group κ

set_option maxHeartbeats 2100000 in
-- The original marked core and deck coercions elaborate together.
/-- In the actual cofinite parent containing this mixed marked group,
each original simple reference waist is still simple and primitive.
It is contained in the open old chamber, with the same marked deck word. -/
theorem original_mixed_cuff_realizes_in_cofinite_parent_chamber_of_peripheral
    (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
      (Ico 0 (Classes.length l.group (κ i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
    (z : ℍ) (hz : z ∈ FiniteCut.cutOpen l.group F) (q : PSL2)
    (hGroup : Deck (cutSurface Γ.val l F z) =
      (Deck (BorderedWP.markedImage rho)).map (MulAut.conj q).toMonoidHom)
    (a : PSLAxis R.val)
    (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period)) :
    ∃ b : PSLAxis Γ.val, InjOn (projection Γ.val ∘ b.axis) (Ico 0 b.period) ∧
      range b.axis ⊆ FiniteCut.cutComponent l.group F z ∧
      (b.deck : PSL2) = q*rho.val.hom a.deck*q⁻¹ := by
  obtain ⟨rho',_,hMove⟩ := original_bordered_postconjugated_representative rho q
  have hSame : cutSurface Γ.val l F z = BorderedWP.markedImage rho' := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    ext d
    change d ∈ Deck (cutSurface Γ.val l F z) ↔ d ∈ rho'.val.hom.range
    rw [hGroup]
    constructor
    · rintro ⟨c,⟨a,ha⟩,hc⟩
      refine ⟨a,?_⟩
      rw [hMove,ha]
      exact hc
    · rintro ⟨a,rfl⟩
      exact ⟨rho.val.hom a,⟨a,rfl⟩,(hMove a).symm⟩
  let G' := BorderedWP.markedImage rho'
  let m₀ := surfaceLift R.val
  let _ : DiscreteTopology m₀.group := lift_discrete (Deck R.val) m₀
  let _ : IsCancelSMul (Deck R.val) ℍ := native_free_of_torsionFree _ R.val.property.2
  let _ : IsCancelSMul m₀.group ℍ := lift_free (Deck R.val) m₀
  let m' := surfaceLift G'
  let _ : DiscreteTopology m'.group := lift_discrete (Deck G') m'
  let _ : IsCancelSMul (Deck G') ℍ := native_free_of_torsionFree _ G'.property.2
  let _ : IsCancelSMul m'.group ℍ := lift_free (Deck G') m'
  have hSimple : IsSimpleCut R.val (fun _ : Fin 1 => a) :=
    ⟨fun _ => ha,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  obtain ⟨b,hb,hDeck⟩ := actual_marked_simple_cut_of_original_reference rho' m₀ m'
    (fun _ : Fin 1 => a) hSimple
  have hCore := native_cofinite_pieceDomain_eq_core Γ l κ hs hd z hz
  rw [hSame] at hCore
  have hKlein : Convex ℝ (klein '' CoreCover.coreDomain (Deck G')) := by
    rw [←hCore]
    exact pieceDomain_klein_convex l.group F z
  have hInside := original_marked_reference_cuff_in_actual_core_interior_of_peripheral
    P rho' m' hKlein a (b 0) (hDeck 0)
  obtain ⟨cut,v,hS,hTuple,hClosure,hSurface⟩ :=
    native_cofinite_cut_surface_realizes_psl_component Γ l κ hs hd z hz
  have hId : G' = componentSurface Γ.val cut v := hSame.symm.trans hSurface
  let b' : PSLAxis (componentSurface Γ.val cut v) := hId ▸ b 0
  obtain ⟨hAx,hLength,hEl⟩ := axis_cast_boundary hId (b 0)
  have hAxis : range b'.axis ⊆ componentRegion Γ.val cut v := by
    rw [hAx,←(Complement.Classical.cut_component_geometry Γ.val cut hS v).2]
    change range (b 0).axis ⊆ interior (closure (componentRegion Γ.val cut v))
    rw [←hClosure,hCore]
    exact hInside
  have hB' : InjOn (projection (componentSurface Γ.val cut v) ∘ b'.axis) (Ico 0 b'.period) :=
    axis_cast_simple hId (b 0) (hb.1 0)
  obtain ⟨c,hc,_,hCD,hCS⟩ := actual_simple_chamber_axis_embeds_in_parent Γ.val cut v b' hB' hAxis
  have hRegion : FiniteCut.cutComponent l.group F z = componentRegion Γ.val cut v := by
    rw [←pieceDomain_interior_eq_component l.group F z hz,hClosure]
    exact (Complement.Classical.cut_component_geometry Γ.val cut hS v).2
  refine ⟨c,hCS,?_,?_⟩
  · rw [hRegion,hc]
    exact hAxis
  · exact hCD.trans
      (hEl.trans ((congrArg (fun d : Deck G' => d.val) (hDeck 0)).trans (hMove a.deck)))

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

/-- In the actual cofinite parent containing this mixed marked group,
each original simple reference waist is still simple and primitive.
It is contained in the open old chamber, with the same marked deck word. -/
theorem original_mixed_cuff_realizes_in_cofinite_parent_chamber
    (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
      (Ico 0 (Classes.length l.group (κ i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
    (z : ℍ) (hz : z ∈ FiniteCut.cutOpen l.group F) (q : PSL2)
    (hGroup : Deck (cutSurface Γ.val l F z) =
      (Deck (BorderedWP.markedImage rho)).map (MulAut.conj q).toMonoidHom)
    (a : PSLAxis S.reference.val)
    (ha : InjOn (projection S.reference.val ∘ a.axis) (Ico 0 a.period)) :
    ∃ b : PSLAxis Γ.val, InjOn (projection Γ.val ∘ b.axis) (Ico 0 b.period) ∧
      range b.axis ⊆ FiniteCut.cutComponent l.group F z ∧
      (b.deck : PSL2) = q*rho.val.hom a.deck*q⁻¹ :=
  original_mixed_cuff_realizes_in_cofinite_parent_chamber_of_peripheral
    S.referencePeripheral rho Γ l κ hs hd z hz q hGroup a ha

#print axioms original_mixed_cuff_realizes_in_cofinite_parent_chamber

end WP.V5.BoundaryRelabelProposal
