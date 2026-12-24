import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapNestedAway
import Papers.WP.Proof.Spectral.Supercritical.RootLeafIsolation.Connectivity

/-! Literal interior short waists in the original cap correspond to
strictly nested sides of the original simultaneous cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
open Set Topology
open scoped UpperHalfPlane Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.EndpointCuts WP.RandomGeometry.PlanarCut WP.V5.Stage1.RootLeafIsolation

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r : ℕ} (o : T.Orbit g n r) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin r → H.Primitive g n X) (ho : T.orbitMem o X κ)

local notation "B" => A.model g n X
local notation "D" => T.cut o
local notation "R" => Cuts.cut o X κ ho

/-- A different original waist is internal to this actual cap exactly
when its own root-avoiding side is nested in the cap's side. -/
theorem original_trace_inside_cap_iff_nested_pruning_side
    (root : Fin (D).components) (outer inner : Fin r) (hNe : outer ≠ inner)
    (U V : Finset (Fin (D).components))
    (hU : (D).IsSide outer U) (hV : (D).IsSide inner V)
    (hRootU : root ∉ U) (hRootV : root ∉ V)
    (o' : T.Orbit g n 1) (ho' : T.orbitMem o' X (fun _ => κ outer)) :
    pruningTrace A κ inner ⊆ pruningBlock R U \ pruningTrace A κ outer ↔ V ⊆ U := by
  let V₀ := pruningBlock R U \ pruningTrace A κ outer
  let R' := Cuts.cut o' X (fun _ : Fin 1 => κ outer) ho'
  obtain ⟨c,hC,_⟩ := pruningBlock_side_eq_single_cut_piece (ho := ho) AC Cuts outer hU o' ho'
  have hOpen : IsOpen V₀ := by
    change IsOpen (pruningBlock R U \ pruningTrace A κ outer)
    rw [hC]
    exact ((R').piece c).image_open
  constructor
  · intro hInt
    have hEnds (s : Fin 2) : (D).edgeVertex (inner,s) ∈ U := by
      let v := (D).edgeVertex (inner,s)
      obtain ⟨x,hx⟩ := WP.Critical.PantsCluster.primitive_trace_nonempty (B)
        (A.primitiveEquiv g n X (κ inner))
      have hxV : x ∈ V₀ := hInt hx
      have hFront : x ∈ frontier (pruningPieceInterior R v) :=
        (mem_pruningPiece_frontier (ho := ho) AC Cuts).mpr ⟨inner,s,rfl,hx⟩
      obtain ⟨y,hyV,hyI⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hFront)
        V₀ (hOpen.mem_nhds hxV)
      have hyU : y ∈ pruningBlock R U := hyV.1
      rw [pruningPieceInterior,(R).image_eq] at hyI
      rcases (mem_pruningBlock (ho := ho) AC Cuts).mp hyU with ⟨w,hw,hyw⟩ | ⟨e,t,he,hyt⟩
      · rw [pruningPieceInterior,(R).image_eq] at hyw
        have heq : w = v := hyw.choose_spec.symm.trans hyI.choose_spec
        change v ∈ U
        rwa [←heq]
      · exact (hyI.choose e hyt).elim
    have hInternal : inner ∈ (D).internalEdges U :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hEnds 0,hEnds 1⟩
    exact side_subset_of_internal_edge (D) root inner outer V U hV hU hRootV hRootU hInternal
  · intro hVU x hx
    have hCross := side_crossing (D) inner V hV
    have hxV : x ∈ pruningBlock R V := by
      apply (mem_pruningBlock (ho := ho) AC Cuts).mpr
      unfold Xor at hCross
      rcases hCross with h | h
      · exact Or.inr ⟨inner,0,h.1,hx⟩
      · exact Or.inr ⟨inner,1,h.1,hx⟩
    exact ⟨pruningBlock_mono R hVU hxV,
      nested_physical_branch_avoids_outer_trace A T AC Cuts o X κ ho outer inner hNe
        U V hU hV hVU hxV⟩

end WP.V5.Stage1.PruningAttachment
