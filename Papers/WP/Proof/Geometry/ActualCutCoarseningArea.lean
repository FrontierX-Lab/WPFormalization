import Papers.WP.Proof.Geometry.ActualCutCoarsening
import Papers.WP.Proof.Local.PreassignedCut.AssignedFactory
import Papers.WP.Proof.Geometry.CoherentSL.Area
import Papers.WP.Proof.Topology.ActualMarkedCutAreaEuler

/-! Area in the actual physical component above a finite cut coarsening. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators

namespace WP.V5.EndpointCuts

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {T : MulticurveTopology.{u,v,w,z} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r q : ℕ} {X : G.Moduli g n (fun _ => 0)} (ι : Fin q ↪ Fin r)
  {f : Fin r → H.Primitive g n X} {p : T.Orbit g n r} {o : T.Orbit g n q}
  (hp : T.orbitMem p X f) (ho : T.orbitMem o X (f ∘ ι))
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local notation "Fine" => Cuts.cut p X f hp
local notation "Coarse" => Cuts.cut o X (f ∘ ι) ho
local instance coarseningAreaDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance coarseningAreaFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l

include l
/-- The area of a physical coarse piece is at most the sum of the areas
in its actual fine fibre. The omitted original cuffs contribute zero area. -/
theorem actual_coarsening_area_le_fine_fiber (c : Fin (T.cut o).components) :
    ((Coarse).piece c).model.surface.area univ ≤
      ∑ a ∈ Finset.univ.filter (fun a => actualRefinementParent AC Cuts ι hp ho a = c),
        ((Fine).piece a).model.surface.area univ := by
  let cells := Finset.univ.filter (fun a => actualRefinementParent AC Cuts ι hp ho a = c)
  let U := pruningPieceInterior Coarse c
  let e := sourceIsometry (B).surface hc l
  let classCut := cutClasses (B).surface hc (B).curves l (physicalCut A X f)
  let trace := e '' cutTrace l.group classCut
  have hMeas : MeasurableSet trace :=
    e.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr
      (MarkedCut.cutTrace_closed l.group classCut).measurableSet
  have hNull : (B).surface.area trace = 0 := by
    have hh := (sourceIsometry_area (B).surface hc l).measure_preimage hMeas.nullMeasurableSet
    change (OrbitSurface.area l.group) (e ⁻¹' (e '' cutTrace l.group classCut)) =
      (B).surface.area trace at hh
    rw [preimage_image_eq _ e.injective] at hh
    exact hh.symm.trans (MarkedCut.cutTrace_area_zero l.group classCut)
  have hCover : U \ trace ⊆ ⋃ a ∈ cells, pruningPieceInterior Fine a := by
    rintro x ⟨hx,hTrace⟩
    have hCut : x ∈ cutComplement A f := by
      intro j hα
      apply hTrace
      let α := A.primitiveEquiv g n X (f j)
      let d := primitiveEquiv (B).surface hc (B).curves l α
      have hd : d ∈ classCut := Finset.mem_map.mpr
        ⟨α,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,rfl⟩
      have ha : x ∈ e '' Classes.trace l.group d := by
        rw [primitiveEquiv_trace (B).surface hc (B).curves l α]
        exact hα
      have hh : Classes.trace l.group d ⊆ cutTrace l.group classCut :=
        fun _ hz => ⟨d,hd,hz⟩
      exact image_mono hh ha
    let a := (Fine).componentEquiv (ConnectedComponents.mk ⟨x,hCut⟩)
    have hFine : x ∈ pruningPieceInterior Fine a := by
      rw [pruningPieceInterior,(Fine).image_eq]
      exact ⟨hCut,rfl⟩
    have hParent := actualRefinementParent_subset AC Cuts ι hp ho a hFine
    have hFiber : actualRefinementParent AC Cuts ι hp ho a = c := by
      change x ∈ pruningPieceInterior Coarse c at hx
      rw [pruningPieceInterior,(Coarse).image_eq] at hx hParent
      exact hParent.choose_spec.symm.trans hx.choose_spec
    exact mem_iUnion₂.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hFiber⟩,hFine⟩
  calc
    _ = (B).surface.area U := (Cuts.region o X (f ∘ ι) ho c).area_image.symm
    _ = (B).surface.area (U \ trace) := (measure_sdiff_null hNull).symm
    _ ≤ (B).surface.area (⋃ a ∈ cells, pruningPieceInterior Fine a) := measure_mono hCover
    _ ≤ ∑ a ∈ cells, (B).surface.area (pruningPieceInterior Fine a) :=
      measure_biUnion_finset_le cells _
    _ = _ := Finset.sum_congr rfl (fun a _ => (Cuts.region p X f hp a).area_image)

end WP.V5.EndpointCuts
