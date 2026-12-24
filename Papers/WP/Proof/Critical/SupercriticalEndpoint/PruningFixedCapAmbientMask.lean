import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRegions
import Papers.WP.Proof.Spectral.Supercritical.RetainedCapBudget.Mass
import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualTrimmedCutMass

/-! The original graph side and the cut-open one-waist cap have the same
area on the very same ambient trimming mask. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.PreassignedCut WP.V5.EndpointCuts
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.LeafNeighborhood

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
local instance capAmbientMaskDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance capAmbientMaskFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)
local notation "D" => Cuts.cut o X κ ho

/-- The simultaneous-cut native branch mass is the physical masked area of
the same one-waist component. The one-waist component is chosen by the
original cut graph, and the mask is taken in the original ambient surface. -/
theorem exists_original_single_waist_cap_with_native_mask_mass_and_region
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      ((D).piece c).point '' intrinsicInterior ((D).piece c).model)
    (i : Fin r) (U : Finset (Fin (T.cut o).components)) (hU : (T.cut o).IsSide i U)
    (o' : T.Orbit g n 1) (ho' : T.orbitMem o' X (fun _ => κ i)) :
    let E := cutClasses (B).surface hc (B).curves l (physicalCut A X (fun _ : Fin 1 => κ i))
    ∃ (c : Fin (T.cut o').components) (z : ℍ) (_hz : z ∈ cutOpen l.group E),
      sourceImage B hc l E z = pruningPieceInterior (Cuts.cut o' X (fun _ => κ i) ho') c ∧
      sourceImage B hc l E z = pruningBlock D U \ pruningTrace A κ i ∧
      ∀ (K : Set (OrbitSurface l.group)), MeasurableSet K → K ⊆ complement l.group F →
        (canonicalArea (pieceGroup l.group E z) (pieceDomain l.group E z)
          ((closedPieceAmbientMap l.group E z) ⁻¹' K)).toReal =
            nativeSideMass A T AC o X κ l p U K := by
  let f : Fin 1 → H.Primitive g n X := fun _ => κ i
  let E := cutClasses (B).surface hc (B).curves l (physicalCut A X f)
  let φ := sourceIsometry (B).surface hc l
  obtain ⟨c,hBlock,_⟩ := pruningBlock_side_eq_single_cut_piece (ho := ho) AC Cuts i hU o' ho'
  obtain ⟨z,hz,hzY⟩ := exists_original_component_native_image A T AC o' X f ho' l
    (Cuts.cut o' X f ho') c
  refine ⟨c,z,hz,hzY,hzY.trans hBlock.symm,?_⟩
  intro K hK hAvoid
  let V (j : Fin (T.cut o).components) := ambientComponentImage l.group F (p j)
  let V₀ := ambientComponentImage l.group E z
  have hImage (j : Fin (T.cut o).components) : φ '' V j = pruningPieceInterior D j := hY j
  have hImage₀ : φ '' V₀ = pruningBlock D U \ pruningTrace A κ i := hzY.trans hBlock.symm
  have hMem (x : OrbitSurface l.group) (S : Set (OrbitSurface l.group)) : φ x ∈ φ '' S ↔ x ∈ S :=
    ⟨fun ⟨q,hq,he⟩ => φ.injective he ▸ hq,mem_image_of_mem _⟩
  have hAway {x : OrbitSurface l.group} (hx : x ∈ K) (j : Fin r) :
      φ x ∉ pruningTrace A κ j := by
    intro hj
    let a := A.primitiveEquiv g n X (κ j)
    let d := primitiveEquiv (B).surface hc (B).curves l a
    have hF : d ∈ F := Finset.mem_map.mpr ⟨a,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,rfl⟩
    change φ x ∈ (B).curves.trace a at hj
    rw [←primitiveEquiv_trace (B).surface hc (B).curves l a] at hj
    exact hAvoid hx ⟨d,hF,(hMem x _).mp hj⟩
  have hSide {x : OrbitSurface l.group} (hx : x ∈ K) :
      x ∈ V₀ ↔ ∃ j ∈ U, x ∈ V j := by
    rw [←hMem x V₀,hImage₀,mem_sdiff]
    have hno := hAway hx i
    rw [and_iff_left hno]
    change φ x ∈ (⋃ j ∈ U, closure (pruningPieceInterior D j)) ↔ _
    constructor
    · intro h
      obtain ⟨j,hj,hjV⟩ := mem_iUnion₂.mp h
      rw [closure_eq_self_union_frontier] at hjV
      have hinterior : φ x ∈ pruningPieceInterior D j := hjV.resolve_right (fun hf => by
        obtain ⟨e,b,_,he⟩ := (mem_pruningPiece_frontier (ho := ho) AC Cuts).mp hf
        exact hAway hx e he)
      rw [←hImage j] at hinterior
      exact ⟨j,hj,(hMem x _).mp hinterior⟩
    · rintro ⟨j,hj,hxj⟩
      have hφj := (hMem x _).mpr hxj
      rw [hImage j] at hφj
      exact mem_iUnion₂.mpr ⟨j,hj,subset_closure hφj⟩
  have hUnion : V₀ ∩ K = ⋃ j : U, V j.val ∩ K := by
    ext x
    constructor
    · rintro ⟨hV,hKx⟩
      obtain ⟨j,hj,hxj⟩ := (hSide hKx).mp hV
      exact mem_iUnion.mpr ⟨⟨j,hj⟩,hxj,hKx⟩
    · intro h
      obtain ⟨j,hj,hKx⟩ := mem_iUnion.mp h
      exact ⟨(hSide hKx).mpr ⟨j,j.property,hj⟩,hKx⟩
  have hDisjoint : Pairwise (fun a b : U => Disjoint (V a.val ∩ K) (V b.val ∩ K)) := by
    intro a b hn
    apply Set.disjoint_left.mpr
    intro x ha hb
    have hA : φ x ∈ pruningPieceInterior D a.val :=
      hImage _ ▸ (hMem x _).mpr ha.1
    have hB : φ x ∈ pruningPieceInterior D b.val :=
      hImage _ ▸ (hMem x _).mpr hb.1
    rw [pruningPieceInterior,(D).image_eq] at hA hB
    exact hn (Subtype.ext (hA.choose_spec.symm.trans hB.choose_spec))
  have hMeas (j : U) : MeasurableSet (V j.val ∩ K) :=
    (ambientComponentImage_open l.group F (p j.val)).measurableSet.inter hK
  unfold nativeSideMass
  apply congrArg ENNReal.toReal
  have hCut C q (hq : q ∈ cutOpen l.group C) :
      canonicalArea (pieceGroup l.group C q) (pieceDomain l.group C q)
        ((closedPieceAmbientMap l.group C q) ⁻¹' K) =
          OrbitSurface.area l.group (ambientComponentImage l.group C q ∩ K) := by
    rw [(actual_closed_cut_measurePreserving l.group C q hq).measure_preimage hK.nullMeasurableSet,
      Measure.restrict_apply hK,inter_comm]
  rw [hCut _ _ hz]
  change OrbitSurface.area l.group (V₀ ∩ K) = _
  rw [hUnion,measure_iUnion hDisjoint hMeas,tsum_fintype]
  calc
    _ = ∑ j ∈ U, OrbitSurface.area l.group (V j ∩ K) := Finset.sum_coe_sort U _
    _ = _ := Finset.sum_congr rfl (fun j _ => (hCut _ _ (hp j)).symm)

/-- The simultaneous branch mass on the selected original one-waist
model, for every measurable mask avoiding the full cut. -/
theorem exists_original_single_waist_cap_with_native_mask_mass
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      ((D).piece c).point '' intrinsicInterior ((D).piece c).model)
    (i : Fin r) (U : Finset (Fin (T.cut o).components)) (hU : (T.cut o).IsSide i U)
    (o' : T.Orbit g n 1) (ho' : T.orbitMem o' X (fun _ => κ i)) :
    let E := cutClasses (B).surface hc (B).curves l (physicalCut A X (fun _ : Fin 1 => κ i))
    ∃ (c : Fin (T.cut o').components) (z : ℍ) (_hz : z ∈ cutOpen l.group E),
      sourceImage B hc l E z = pruningPieceInterior (Cuts.cut o' X (fun _ => κ i) ho') c ∧
      ∀ (K : Set (OrbitSurface l.group)), MeasurableSet K → K ⊆ complement l.group F →
        (canonicalArea (pieceGroup l.group E z) (pieceDomain l.group E z)
          ((closedPieceAmbientMap l.group E z) ⁻¹' K)).toReal =
            nativeSideMass A T AC o X κ l p U K := by
  obtain ⟨c,z,hz,hImage,_,hMass⟩ :=
    exists_original_single_waist_cap_with_native_mask_mass_and_region
      A T AC Cuts o X κ ho l p hp hY i U hU o' ho'
  exact ⟨c,z,hz,hImage,hMass⟩

end WP.V5.Stage1.PruningAttachment
