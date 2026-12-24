import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapNestedAway
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapAmbientMask

/-! The literal trimmed away mass in the original bordered cap equals
the fine masked mass of its nested original graph branch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.PreassignedCut WP.V5.EndpointCuts
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift
open WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.RetainedCapBudget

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
local instance capAwayMaskDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance capAwayMaskFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)
local notation "R" => Cuts.cut o X κ ho

/-- The physical numerator in Q.7 is the exact same native branch mass
computed in the full original trimmed graph. -/
theorem native_cap_nested_away_mask_area_eq_original_branch
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      ((R).piece c).point '' intrinsicInterior ((R).piece c).model)
    (i j : Fin r) (hij : i ≠ j)
    (U V : Finset (Fin (T.cut o).components)) (hU : (T.cut o).IsSide i U)
    (hV : (T.cut o).IsSide j V) (hVU : V ⊆ U)
    (o' : T.Orbit g n 1) (ho' : T.orbitMem o' X (fun _ => κ j))
    {Bcap : BorderedGeometry.{u,w}} {Γ : SurfaceGroup}
    (lCap : SL2Lift (Deck Γ)) (C : CoreCoordinateRealization Bcap.surface Γ)
    (γ : Bcap.curves.Primitive) (hs : SimpleTrace Bcap γ)
    (f : Bcap.surface.Point → (B).surface.Point) (hf : IsEmbedding f)
    (hRange : range f = pruningBlock R U)
    (hμ : MeasurePreserving f Bcap.surface.area
      ((B).surface.area.restrict (pruningBlock R U \ pruningTrace A κ i)))
    (hTrace : f ⁻¹' pruningTrace A κ j = Bcap.curves.trace γ)
    (q : Bcap.surface.Point) (hRoot : f q ∈ pruningTrace A κ i)
    (K : Set (OrbitSurface l.group)) (hK : MeasurableSet K) (hAvoid : K ⊆ complement l.group F) :
    let φ := sourceIsometry (B).surface hc l
    let W := (Bcap.curves.trace γ)ᶜ \ connectedComponentIn (Bcap.curves.trace γ)ᶜ q
    (Bcap.surface.area ((f ⁻¹' (φ '' K)) ∩ W)).toReal = nativeSideMass A T AC o X κ l p V K := by
  let φ := sourceIsometry (B).surface hc l
  let E := cutClasses (B).surface hc (B).curves l (physicalCut A X (fun _ : Fin 1 => κ j))
  let Vj := pruningBlock R V \ pruningTrace A κ j
  let Ω := pruningBlock R U \ pruningTrace A κ i
  obtain ⟨c,x,hx,_hC,hImage,hMass⟩ :=
    exists_original_single_waist_cap_with_native_mask_mass_and_region
      A T AC Cuts o X κ ho l p hp hY j V hV o' ho'
  have hAway := native_cap_away_side_eq_nested_original_pruning_block A T AC Cuts o X κ ho
    i j hij U V hU hV hVU o' ho' lCap C γ hs f hf hRange hTrace q hRoot
  have hVj : Vj ⊆ Ω := by
    intro y hy
    exact ⟨pruningBlock_mono R hVU hy.1,
      nested_physical_branch_avoids_outer_trace A T AC Cuts o X κ ho i j hij
        U V hU hV hVU hy.1⟩
  have hImg : φ '' ambientComponentImage l.group E x = Vj := hImage
  have hVMeas : MeasurableSet Vj := by
    rw [←hImg]
    exact φ.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr
      (ambientComponentImage_open l.group E x).measurableSet
  have hKMeas : MeasurableSet (φ '' K) :=
    φ.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hK
  have hKV := hKMeas.inter hVMeas
  have hCut := hμ.measure_preimage hKV.nullMeasurableSet
  rw [Measure.restrict_apply hKV,
    inter_eq_left.mpr (inter_subset_right.trans hVj)] at hCut
  have hSource := (sourceIsometry_area (B).surface hc l).measure_preimage hKV.nullMeasurableSet
  change OrbitSurface.area l.group (φ ⁻¹' ((φ '' K) ∩ Vj)) = _ at hSource
  rw [preimage_inter,←hImg,preimage_image_eq _ φ.injective,preimage_image_eq _ φ.injective,hImg] at hSource
  have hClosed := (actual_closed_cut_measurePreserving l.group E x hx).measure_preimage
    hK.nullMeasurableSet
  rw [Measure.restrict_apply hK] at hClosed
  change (Bcap.surface.area ((f ⁻¹' (φ '' K)) ∩ _)).toReal = _
  rw [hAway,←preimage_inter,hCut,←hSource,←hClosed]
  exact hMass K hK hAvoid

end WP.V5.Stage1.PruningAttachment
