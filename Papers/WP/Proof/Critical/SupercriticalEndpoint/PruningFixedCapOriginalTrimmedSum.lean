import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapMarkedInnerWaists
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapNestedFullArea
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapNestedEligibility
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapNestedSum
import Papers.WP.Proof.Local.BorderedSource.ActualCapSourceMeasure
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapAmbientTrimmedMass
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningTrimmedPrimitiveMass

/-! On the identical original marked cap, the entire nested dual-energy
sum with the original simultaneous collar trimming is bounded by the
fixed-positive WP cap majorant. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000

open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.PreassignedCut WP.V5.EndpointCuts
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.Local.BorderedSource WP.V5.Spectral
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FermiCollar WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.RootLeafIsolation WP.V5.Stage1.LeafNeighborhood
open WP.RandomGeometry.PlanarCut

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
local notation "D" => T.cut o
local notation "R" => Cuts.cut o X κ ho
local instance originalCapSumDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance originalCapSumFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface B) hc (BorderedGeometry.curves B) l
  (physicalCut A X κ)
local notation "E" i => cutClasses (BorderedGeometry.surface B) hc (BorderedGeometry.curves B) l
  (physicalCut A X (fun _ : Fin 1 => κ i))
local notation "hf" => source_lift_finite_area (BorderedGeometry.surface B) hc l

theorem original_trimmed_nested_attachment_le_native_fixed_cap_majorant
    (p : Fin (D).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      ((R).piece c).point '' intrinsicInterior ((R).piece c).model)
    (U : Fin r → Finset (Fin (D).components))
    (hSide : ∀ i, (D).IsSide i (U i)) (hGen : ∀ i, (D).SideGenus (U i) 0)
    (root : Fin (D).components) (hRoot : ∀ i, root ∉ U i) (i : Fin r)
    (z : ℍ) (hz : z ∈ cutOpen l.group (E i))
    (hs : ∀ c ∈ E i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ E i, ∀ d ∈ E i, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (hOne : (OriginalBD.borderedGeometry l.group (E i) z hz hf hs hd).boundaries = 1)
    (hOpen : sourceImage B hc l (E i) z = pruningBlock R (U i) \ pruningTrace A κ i)
    (M : HuangBorderedModuliFamily.{u,v,w} G)
    (hSt : Stable 0 (((D).cuspSet (U i)).card+1))
    (Xcap : G.Moduli 0 (((D).cuspSet (U i)).card+1)
      (carrierBoundaryLengths ((D).cuspSet (U i)).card (fun _ : Fin 1 => H.length (κ i))))
    (d b : ℝ) (hb : 0 ≤ b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hπ : b ≤ Real.pi / 6) (hdb : d ≤ b / 4) (hlen : ∀ j, H.length (κ j) ≤ d)
    {Γ : SurfaceGroup} (lCap : SL2Lift (Deck Γ))
    (Ccut : CoreCoordinateRealization (finiteCutQuotientSurface l.group hf (E i) hs hd z hz) Γ)
    (Ccap : let k := ((D).cuspSet (U i)).card
      let Y := M.realize 0 k 1 hSt (fun _ => H.length (κ i)) (fun _ => H.length_pos (κ i)) Xcap
      CoreCoordinateRealization Y.model.surface Γ) :
    let K := actualTrimmedAmbient l.group F b
    let mass (j : Fin r) := nativeSideMass A T AC o X κ l p (U j) K
    (∑ j ∈ (D).internalEdges (U i), ENNReal.ofReal ((mass j / mass i)^2 *
      (conductance (H.length (κ j)) (physicalTrimmingRadius (H.length (κ j)) b))⁻¹)) ≤
      nativeFixedCapAttachmentMajorant M ((D).cuspSet (U i)).card hSt
        (H.length (κ i)) (H.length_pos (κ i)) d Xcap := by
  intro K mass
  let k := ((D).cuspSet (U i)).card
  let L := H.length (κ i)
  let hL := H.length_pos (κ i)
  let Y := M.realize 0 k 1 hSt (fun _ => L) (fun _ => hL) Xcap
  let q := curveParam Y.model (Y.boundary.curve (Y.boundaryIndex 0)) 0
  let φ := sourceIsometry (B).surface hc l
  let P₀ := closedPieceAmbientMap l.group (E i) z ∘ (Ccut.point ∘ Ccap.point.symm)
  let f := φ ∘ P₀
  let Kcap := f ⁻¹' (φ '' K)
  let J := (D).internalEdges (U i)
  let ℓ (j : Fin r) := ((D).cuspSet (U j)).card
  let t (j : Fin r) := H.length (κ j)
  have hK := actualTrimmedAmbient_measurable l.group F b
  have hLen : ∀ c ∈ F, Classes.length l.group c < b := by
    intro c hcF
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hcF
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    simp only [Equiv.toEmbedding_apply]
    rw [primitiveEquiv_length,A.length_eq]
    linarith [H.length_pos (κ j),hlen j]
  have hAvoid := actual_trimmed_ambient_subset_cut_complement l.group F b hLen
  have hLt : d < b := by linarith [H.length_pos (κ i),hlen i]
  have hSingle (j : Fin r) : ∃ q : T.Orbit g n 1, T.orbitMem q X (fun _ => κ j) := by
    obtain ⟨q,hq,_⟩ := T.orbit_partition X (fun _ : Fin 1 => κ j)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => T.orbit_simple o X κ ho j)
      (fun a b hab => (hab (Subsingleton.elim a b)).elim)
    exact ⟨q,hq⟩
  obtain ⟨oi,hoi⟩ := hSingle i
  have hMass : mass i = (Y.model.surface.area Kcap).toReal := by
    obtain ⟨ci,y,hy,_,hOpen',hMass⟩ :=
      exists_original_single_waist_cap_with_native_mask_mass_and_region
        A T AC Cuts o X κ ho l p hp hY i (U i) (hSide i) oi hoi
    have hImg : ambientComponentImage l.group (E i) z =
        ambientComponentImage l.group (E i) y :=
      (Set.image_injective.mpr φ.injective) (hOpen.trans hOpen'.symm)
    have hArea := actual_same_marked_core_cap_ambient_measurePreserving l.group hf
      (E i) hs hd z hz Ccut Ccap
    have hNative := hArea.measure_preimage hK.nullMeasurableSet
    have hOther := (actual_closed_cut_measurePreserving l.group (E i) y hy).measure_preimage
      hK.nullMeasurableSet
    have hMask : Kcap = P₀ ⁻¹' K := by
      change P₀ ⁻¹' (φ ⁻¹' (φ '' K)) = _
      rw [preimage_image_eq _ φ.injective]
    rw [Measure.restrict_apply hK,hImg,←Measure.restrict_apply hK,←hOther] at hNative
    exact (hMass K hK hAvoid).symm.trans (congrArg ENNReal.toReal hNative.symm)
      |>.trans (congrArg (fun S => (Y.model.surface.area S).toReal) hMask.symm)
  have hBk : 2 ≤ k := by
    have hh := LogCuspBudget.planar_side_vertex_budget (D) (T.cut_stable o) i (U i) (hSide i) (hGen i)
    have hn := Finset.card_pos.mpr (hSide i).1
    change 2 ≤ ((D).cuspSet (U i)).card
    omega
  have hHalf : Real.pi * ((k : ℝ) - 1) ≤ (Y.model.surface.area Kcap).toReal := by
    rw [←hMass]
    obtain ⟨_,_,_,_,hm,hh⟩ := exists_original_single_waist_cap_with_half_trimmed_mass
      A T AC Cuts o X κ ho l p hp hY i (U i) (hSide i) (hGen i) oi hoi b d hb hsmall hπ hdb hlen
    exact hh.trans_eq hm
  have hq : q ∈ intrinsicBoundary Y.model := by
    rw [←Y.boundary.cover]
    apply mem_iUnion.mpr
    refine ⟨Y.boundaryIndex 0,?_⟩
    exact ⟨_, mem_range_self 0, rfl⟩
  obtain ⟨hfEmb,hfRange,hfRoot⟩ := original_marked_cap_closed_embedding_and_waist
    A T AC Cuts o X κ ho l i (U i) z hz hs hd hOne hOpen Ccut Ccap q hq
  have hfμ := actual_same_marked_core_cap_original_measurePreserving B hc l (E i) hs hd z hz Ccut Ccap
  dsimp only at hfμ
  rw [hOpen] at hfμ
  have hLtCusps (j : Fin r) (hj : j ∈ J) : (D).cuspSet (U j) ⊂ (D).cuspSet (U i) :=
    (WP.V5.Stage1.PruningTrimmedLengths.internal_edge_iff_strict_nested_cusps
      (D) U hSide hGen (T.cut_stable o) root hRoot j i).mp hj
  have hNe (j : Fin r) (hj : j ∈ J) : i ≠ j := by
    intro he
    exact (Finset.ssubset_iff_subset_ne.mp (hLtCusps j hj)).2 (he ▸ rfl)
  have hSub (j : Fin r) (hj : j ∈ J) : U j ⊆ U i :=
    side_subset_of_internal_edge (D) root j i (U j) (U i) (hSide j) (hSide i)
      (hRoot j) (hRoot i) hj
  obtain ⟨γ₀,hInject,hγ₀⟩ := original_marked_cap_inner_waists
    A T AC Cuts o X κ ho l i (U i) z hz hs hd hOne hOpen Ccut Ccap
  have hIn (j : Fin r) (hj : j ∈ J) :
      pruningTrace A κ j ⊆ pruningBlock R (U i) \ pruningTrace A κ i :=
    (original_trace_inside_cap_iff_nested_pruning_side A T AC Cuts o X κ ho
      root i j (hNe j hj) (U i) (U j) (hSide i) (hSide j) (hRoot i) (hRoot j) oi hoi).mpr (hSub j hj)
  let γ (j : Fin r) := if hj : j ∈ J then γ₀ ⟨j,hIn j hj⟩ else Y.boundary.curve (Y.boundaryIndex 0)
  have hγ (j : Fin r) (hj : j ∈ J) :
      Y.model.curves.trace (γ j) ⊆ intrinsicInterior Y.model ∧ SimpleTrace Y.model (γ j) ∧
        Y.model.curves.length (γ j) = t j ∧ f ⁻¹' pruningTrace A κ j = Y.model.curves.trace (γ j) := by
    simpa only [γ,dite_eq_left hj] using hγ₀ ⟨j,hIn j hj⟩
  have hInject' : InjOn γ (↑J : Set (Fin r)) := by
    intro a ha c hcJ he
    change a ∈ J at ha
    change c ∈ J at hcJ
    simpa only [γ,dite_eq_left ha,dite_eq_left hcJ] using congrArg Subtype.val
      (hInject (by simpa only [γ,dite_eq_left ha,dite_eq_left hcJ] using he))
  apply le_trans _ (native_fixed_cap_masked_attachment_le_majorant M k hSt L hL d b Xcap hBk hLt Kcap hHalf)
  apply original_nested_branch_weight_sum_le_fixed_cap M k hSt L hL d b Xcap
    J ℓ γ hInject' Kcap (mass i) mass t
  · intro j hj
    have hBudget := LogCuspBudget.planar_side_vertex_budget (D) (T.cut_stable o) j
      (U j) (hSide j) (hGen j)
    have hn := Finset.card_pos.mpr (hSide j).1
    exact ⟨by dsimp only [ℓ]; omega,Finset.card_lt_card (hLtCusps j hj)⟩
  · intro j hj
    apply (Y.model.curves.mem_short d (γ j)).mpr
    exact (hγ j hj).2.2.1.trans_le (hlen j)
  · exact fun j hj => (hγ j hj).2.1
  · exact fun j hj => (hγ j hj).1
  · intro j hj
    obtain ⟨oj,hoj⟩ := hSingle j
    exact native_cap_nested_full_away_area_eq_original_cusp_count A T AC Cuts o X κ ho l p hp hY
      i j (hNe j hj) (U i) (U j) (hSide i) (hSide j) (hGen j) (hSub j hj) oj hoj lCap Ccap (γ j)
      (hγ j hj).2.1 f hfEmb.isEmbedding hfRange hfμ (hγ j hj).2.2.2 q hfRoot
  · intro j hj
    obtain ⟨oj,hoj⟩ := hSingle j
    exact (native_cap_nested_away_mask_area_eq_original_branch A T AC Cuts o X κ ho l p hp hY
      i j (hNe j hj) (U i) (U j) (hSide i) (hSide j) (hSub j hj) oj hoj lCap Ccap (γ j)
      (hγ j hj).2.1 f hfEmb.isEmbedding hfRange hfμ (hγ j hj).2.2.2 q hfRoot K hK hAvoid).symm
  · exact hMass
  · exact fun j hj => (hγ j hj).2.2.1.symm

end WP.V5.Stage1.PruningAttachment
