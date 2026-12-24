import Papers.WP.Proof.Local.GenuineCutModuli.ActualPositiveCapIntegral
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeMarkedCuspVertex
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutNativeComponentsBetween
import Papers.WP.Proof.Local.BorderedSource.FixedCapPhysicalOrbit
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedSingletonShoreTransport

/-! Transport the actual labelled reference vertices to the original physical two-shore cut. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

open WP.V5.Stage1.SphereEdge WP.RandomGeometry WP.V5.Spectral WP.V5.Stage1.PruningAttachment

open WP.V5.Local.CuspLabels
open WP.Geometry.HyperbolicModel.FiniteCut.RegionCompletion
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory (Components)
open WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.FiniteCut (pieceGroup)

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
local notation "Γ" => R.val
local notation "β" => peripheralCuspClassEquiv Γ l P

theorem native_downstairs_peripheral_vertex {r : ℕ} (cut : Fin r → PSLAxis Γ) (i : Fin n) :
    originalNativeCutDownstairsVertexEquiv Γ l cut
      (FiniteCut.GlobalFactory.cuspVertex l.group
        (orderedCut l.group (prescribedNativeTuple Γ l cut)) ((β) i)) =
      downstairsComponent Γ cut (WP.V5.Local.CuspLabels.cuspVertex Γ cut P i) := by
  let U := orderedCut l.group (prescribedNativeTuple Γ l cut)
  let c := WP.V5.Local.CuspLabels.cuspVertex Γ cut P i
  let p := WP.V5.Spectral.ActualCuspCountProof.peripheralPrimitive Γ l P i
  have h : l.equivalence p.val = P.generator i := l.equivalence.apply_symm_apply _
  obtain ⟨z,hz⟩ := componentRegion_nonempty Γ cut c
  let hz' := (prescribedNativeTuple_cutOpen Γ l cut).symm ▸ hz.1
  let g : CutTree.componentStabilizer Γ cut c := ⟨l.equivalence p.val,
    h.symm ▸ cuspVertex_fixed Γ cut P i⟩
  let a := (originalNativePieceStabilizerEquiv Γ l cut c z hz).symm g
  have ha : a.val = (p.val : SL(2,ℝ)) :=
    congrArg Subtype.val (l.equivalence.symm_apply_apply p.val)
  have hcp := original_cuspVertex_of_mem_pieceGroup l.group U z hz' p (ha ▸ a.property)
  exact (congrArg (originalNativeCutDownstairsVertexEquiv Γ l cut) hcp).trans
    (originalNativeCutDownstairsVertexEquiv_factoryVertex Γ l cut c z hz)

variable (E : ReferencePants R P 0) (j : Fin 1 ↪ Fin (pantsDimension 0 n))
local notation "F" => actualReferencePantsCut R l P E
local notation "Kcut" => fun i => E.axis (j i)
local notation "κ" => (F).classes ∘ j
local notation "hf" => actual_reference_native_finite_area R l
local notation "D" => cutData l.group κ ((F).injective.comp j.injective)
  (fun i => (F).simple (j i)) (fun i k h => (F).disjoint (j i) (j k) (j.injective.ne h)) hf β

set_option maxHeartbeats 1000000 in
-- The native cut index is transported through the two actual component equivalences.
theorem exists_actual_cap_component_labels (I : Finset (Fin n))
    (h : Nonempty ((D).Isomorphism (capCut I))) :
    ∃ e : DownstairsVertex Γ Kcut ≃ Fin 2,
      ∀ i, e (downstairsComponent Γ Kcut (WP.V5.Local.CuspLabels.cuspVertex Γ Kcut P i)) =
        if i ∈ I then 0 else 1 := by
  let a := Kcut
  have ha : IsSimpleCut Γ a :=
    ⟨fun i => E.simple (j i),fun i k h => E.disjoint (j i) (j k) (j.injective.ne h)⟩
  let τ := prescribedNativeTuple Γ l a
  let ht := prescribedNativeTuple_simple_disjoint Γ l a ha
  have he := original_native_cut_descriptor_tuple_congr l.group τ (κ)
    ht.1 ((F).injective.comp j.injective) ht.2.1 (fun i => (F).simple (j i)) ht.2.2
    (fun i k h => (F).disjoint (j i) (j k) (j.injective.ne h)) hf β
    (original_adapted_prescribed_native_tuple R l P E j)
  rw [←he] at h
  obtain ⟨A⟩ := h
  let c := componentEquiv l.group τ ht.1 ht.2.1 ht.2.2 hf β
  let b := originalNativeCutDownstairsVertexEquiv Γ l a
  refine ⟨b.symm.trans (c.trans A.vertexEquiv),fun i => ?_⟩
  rw [←native_downstairs_peripheral_vertex P l (Kcut)]
  change A.vertexEquiv (c (b.symm (b _))) = _
  rw [b.symm_apply_apply]
  exact A.cusp_eq i

end WP.V5.GenuineChildCut
