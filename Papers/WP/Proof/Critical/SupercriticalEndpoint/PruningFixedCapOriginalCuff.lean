import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapOriginalPlanarity
import Papers.WP.Proof.Geometry.ActualRelativeExteriorConsequences.NativeCardinality
import Papers.WP.Proof.Geometry.OriginalMarkedCut.Pants
import Papers.WP.Proof.Topology.ActualFiniteCutSameImageCusps
import Papers.WP.Proof.RandomGeometry.PrimitiveOneEdgeClassification

/-! The one inherited boundary on a planar pruning cap is forced by
the physical complement of its own original separating waist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8200000

open Set Topology
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.PreassignedCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ExteriorConsequences
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory RegionCompletion
open WP.Geometry.HyperbolicCusps

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r : ℕ} (o : T.Orbit g n r) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin r → H.Primitive g n X) (ho : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance nativeCuffDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance nativeCuffFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "E" i => cutClasses (BorderedGeometry.surface B) hc (BorderedGeometry.curves B) l
  (physicalCut A X (fun _ : Fin 1 => κ i))
local notation "hf" => source_lift_finite_area (BorderedGeometry.surface B) hc l

include Cuts ho in
theorem original_native_separating_waist_has_one_cuff
    (hg : 1 ≤ g) (i : Fin r) (U : Finset (Fin (T.cut o).components))
    (hU : (T.cut o).IsSide i U) (hGen : (T.cut o).SideGenus U 0)
    (z : ℍ) (hz : z ∈ cutOpen l.group (E i))
    (hs : ∀ c ∈ E i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ E i, ∀ d ∈ E i, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d)) :
    (OriginalBD.borderedGeometry l.group (E i) z hz hf hs hd).boundaries = 1 := by
  let f : Fin 1 → H.Primitive g n X := fun _ => κ i
  obtain ⟨oi,hoi,_⟩ := T.orbit_partition X f (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => T.orbit_simple o X κ ho i) (fun a b hab => (hab (Subsingleton.elim a b)).elim)
  have hPlan : (T.cut oi).PlanarSide 0 ((T.cut o).cuspSet U) :=
    (T.planarSide_iff oi X f hoi hg 0 _).mp
      ((T.planarSide_iff o X κ ho hg i _).mpr ⟨U,hU,hGen,rfl⟩)
  have hTwo : (T.cut oi).components = 2 := by
    rcases OneEdgeCut.components_one_or_two (T.cut oi) (T.cut_connected oi) with h1 | h2
    · obtain ⟨S,hS,_,_⟩ := hPlan
      obtain ⟨a,ha⟩ := hS.1
      obtain ⟨b,hb⟩ := hS.2.1
      have he : a = b := (finCongr h1).injective (Subsingleton.elim _ _)
      exact ((Finset.mem_sdiff.mp hb).2 (he ▸ ha)).elim
    · exact h2
  let e := primitiveEquiv (B).surface hc (B).curves l
  let d : Fin 1 → Classes.Primitive l.group := fun j => e (A.primitiveEquiv g n X (f j))
  let E₁ := MarkedCut.orderedCut l.group d
  have hE : E₁ = (E i) := by
    ext c
    simp [E₁,d,f,MarkedCut.orderedCut,physicalCut,cutClasses,e]
  have hdz : z ∈ cutOpen l.group E₁ := hE.symm ▸ hz
  have hds : ∀ j, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (d j)).axis)
      (Ico 0 (Classes.length l.group (d j))) := fun j =>
    hs _ (hE ▸ Finset.mem_image_of_mem d (Finset.mem_univ j))
  have hdd : ∀ j k, j ≠ k → Disjoint (Classes.trace l.group (d j)) (Classes.trace l.group (d k)) :=
    fun j k hn => (hn (Subsingleton.elim j k)).elim
  have hdi : Function.Injective d := fun _ _ _ => Subsingleton.elim _ _
  let _ : Finite (ParabolicCuspClass l.group) := finite_parabolicCuspClass l.group hf
  let β : Fin (Nat.card (ParabolicCuspClass l.group)) ≃ ParabolicCuspClass l.group :=
    (Finite.equivFinOfCardEq rfl).symm
  let C := OriginalMarkedCut.cutData B hc l d hdi hds hdd β
  have hComp : OriginalMarkedCut.sourceComplement B hc l d = cutComplement A f := by
    ext q
    simp only [OriginalMarkedCut.sourceComplement,OriginalMarkedCut.sourceCurve,cutComplement,
      Set.mem_ofPred_eq,d,e,Equiv.symm_apply_apply]
  let hIso : ConnectedComponents (OriginalMarkedCut.sourceComplement B hc l d) ≃
      Fin (T.cut oi).components := hComp.symm ▸ (Cuts.cut oi X f hoi).componentEquiv
  have hNativeTwo : C.components = 2 := by
    have h := Fintype.card_congr
      ((OriginalMarkedCut.sourceComponentIndex B hc l d hdi hds hdd β).symm.trans hIso)
    simpa only [Fintype.card_fin,hTwo] using h
  have hConn : C.ConnectedWithin Finset.univ := MarkedCut.cut_connected l.group d hdi hds hdd hf β
  let v₀ : Components l.group E₁ :=
    ConnectedComponents.mk (⟨OrbitSurface.projection l.group z,hdz⟩ : complement l.group E₁)
  let c₀ : Fin C.components := MarkedCut.componentEquiv l.group d hdi hds hdd hf β v₀
  obtain ⟨slot,hSlot⟩ := CutGraphData.edgeVertex_surjective C (by decide : 1 ≤ 1) hConn c₀
  let _ : Unique {s : Fin 1 × Fin 2 // C.edgeVertex s = c₀} :=
    ⟨⟨⟨slot,hSlot⟩⟩,fun s => Subtype.ext
      ((OneEdgeCut.edgeVertex_injective C hConn hNativeTwo) (s.property.trans hSlot.symm))⟩
  have hDeg : CutGraphData.degree C c₀ = 1 := by
    unfold CutGraphData.degree
    exact Fintype.card_unique
  have hb := (OriginalMarkedCut.pieceAt_boundaries B hc l d hdi hds hdd β c₀).trans hDeg
  let z₀ := lift l.group E₁ v₀
  let hz₀ := lift_mem l.group E₁ v₀
  let Hs := MarkedCut.orderedCut_simple l.group d hds
  let Hd := MarkedCut.orderedCut_disjoint l.group d hdd
  have hBn : (OriginalBD.borderedGeometry l.group E₁ z₀ hz₀ hf Hs Hd).boundaries = 1 := by
    change (OriginalBD.borderedGeometry l.group E₁
      (lift l.group E₁ ((MarkedCut.componentEquiv l.group d hdi hds hdd hf β).symm c₀))
      (lift_mem l.group E₁ ((MarkedCut.componentEquiv l.group d hdi hds hdd hf β).symm c₀))
      hf Hs Hd).boundaries = 1 at hb
    simpa only [c₀,Equiv.symm_apply_apply] using hb
  have hΩ : ambientComponentImage l.group E₁ z₀ = ambientComponentImage l.group (E i) z := by
    have h := componentImage_eq_ambient_of_root l.group E₁ v₀ z hdz rfl
    change ambientComponentImage l.group E₁ z₀ = _ at h
    exact h.trans (congrArg (fun F => ambientComponentImage l.group F z) hE)
  let P₀ := IntrinsicBoundary.intrinsicPiece l.group E₁ z₀ hz₀ hf Hs Hd
  let P₁ := IntrinsicBoundary.intrinsicPiece l.group (E i) z hz hf hs hd
  have hPI : P₀.point '' intrinsicInterior P₀.model = P₁.point '' intrinsicInterior P₁.model := by
    exact (IntrinsicBoundary.ambient_image_interior l.group E₁ z₀ hz₀ hf Hs Hd).trans
      (hΩ.trans (IntrinsicBoundary.ambient_image_interior l.group (E i) z hz hf hs hd).symm)
  let C₀ := sameImageCompletion l.group E₁ (E i) z₀ z hf hz₀ hz Hs Hd hs hd hPI
  let q := C₀.point.toHomeomorph.subtype C₀.boundary
  have hEqCard := Nat.card_congr (connectedComponentsEquiv q)
  change Nat.card (ConnectedComponents (intrinsicBoundary P₀.model)) =
    Nat.card (ConnectedComponents (intrinsicBoundary P₁.model)) at hEqCard
  change Nat.card (ConnectedComponents (intrinsicBoundary
    (OriginalBD.borderedGeometry l.group E₁ z₀ hz₀ hf Hs Hd))) =
    Nat.card (ConnectedComponents (intrinsicBoundary
      (OriginalBD.borderedGeometry l.group (E i) z hz hf hs hd))) at hEqCard
  rw [IntrinsicBoundary.intrinsicBoundary_eq,IntrinsicBoundary.intrinsicBoundary_eq] at hEqCard
  change (OriginalBD.borderedGeometry l.group E₁ z₀ hz₀ hf Hs Hd).boundaries =
    (OriginalBD.borderedGeometry l.group (E i) z hz hf hs hd).boundaries at hEqCard
  exact hEqCard.symm.trans hBn

end WP.V5.Stage1.PruningAttachment
