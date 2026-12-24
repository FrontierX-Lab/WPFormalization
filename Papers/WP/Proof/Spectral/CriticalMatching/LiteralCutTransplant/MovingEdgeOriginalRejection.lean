import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.OriginalGoodPants
import Papers.WP.Proof.Geometry.ActualCutNeighborhood.SameImage
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeNumericalWitness
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeMarkedWitnessIntegral
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeConditionalCloseRoot

/-! The original rejected tuple is counted by an actual augmented cut on
that same WP surface. Both mixed Campbell order and all old physical
length windows are retained. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.LeafNeighborhood
open WP.V5.Critical.DisjointPants WP.V5.Stage1.TrueCutExpectation
open scoped UpperHalfPlane MatrixGroups BigOperators Classical ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u,v,w,uT} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (RG : MulticurveRestrictionGeometry G H T)
  {g n k : ℕ} (X : G.Moduli g n (fun _ => 0)) (S R : ℝ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local notation "Candidate" => {γ : H.Primitive g n X // γ ∈ H.shortPlanar X 2 S}
local instance : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free (B).surface l

include RG in
/-- Every rejected original marked tuple has a genuine augmenting
multicurve with at most two new slots and its bounded fine root in the actual
original marked complement. The original ordered waist windows survive. -/
theorem moving_edge_rejected_original_tuple_relative_witness
    (hg : 2 ≤ g) (hS : 0 ≤ S) (hR : 0 ≤ R)
    (p : OrderedTuple T (r:=k) X S)
    (hBad : ∃ i, ¬ originalMovingPantsGood AC Cuts (by omega : 1 ≤ g) X S l R
      ⟨p.val.val i,p.val.property.2 i⟩) :
    ∃ (o : T.Orbit g n k) (leaf : Fin k → Fin (T.cut o).components)
      (ν : Fin 3) (q : T.Orbit g n (k+ν.val)) (ι : Fin k ↪ Fin (k+ν.val))
      (τ : Fin (k+ν.val) → H.Primitive g n X),
        T.orbitMem o X p.val.val ∧ (∀ i,PantsLeafData (T.cut o) i (leaf i)) ∧
        T.orbitMem q X τ ∧ (∀ j, τ (ι j) = p.val.val j) ∧
        (∑ e ∈ Finset.univ.filter (· ∉ range ι),H.length (τ e)) ≤ 4*(S+(2*R+1)) ∧
        Nonempty (ActualRelativePantsRoot (T.cut q) (T.cut o) ι leaf) := by
  let κ := p.val.val
  let γ (i : Fin k) : Candidate := ⟨κ i,p.val.property.2 i⟩
  have hg₁ : 1 ≤ g := by omega
  have hType (i : Fin k) := ((H.mem_shortPlanar X 2 S (κ i)).mp (γ i).property).2
  choose U hU hCard using hType
  obtain ⟨o,ho,_⟩ := T.orbit_partition X κ p.val.property.1
    (fun i => H.planar_simple _ _ (hU i)) p.property
  have hLeaves (i : Fin k) := planar_two_cusp_leaf_labels (T.cut o) (T.cut_stable o)
    i (U i) ((T.planarSide_iff o X κ ho hg₁ i (U i)).mp (hU i)) (hCard i)
  choose leaf hLeaf _hLabels using hLeaves
  choose z hz hY using (fun i => exists_original_component_native_image A T AC o X κ ho l
    (Cuts.cut o X κ ho) (leaf i))
  let F := cutClasses (B).surface hc (B).curves l (physicalCut A X κ)
  let P (i : Fin k) := (Cuts.cut o X κ ho).piece (leaf i)
  have hLength (i : Fin k) := ((H.mem_shortPlanar X 2 S (κ i)).mp (γ i).property).1
  obtain ⟨i,hi⟩ := hBad
  have hSame (j : Fin k) := originalMovingPants_eq_retained_leaf AC Cuts hg₁ X S
    (γ j) o κ ho j rfl (leaf j) (hLeaf j)
  rcases originalMovingPants_not_good_witness AC Cuts hg₁ X S l R (γ i) hi with
    ⟨z₀,hz₀,hZ₀,hCollision⟩ | ⟨β,hβNe,hClose⟩
  · have hF : ¬Function.Injective
        (jointNeighborhoodProjection l.group (fun _ : Fin k => F) z (fun _ => R)) := by
      intro hJoint
      have hInj := ((joint_projection_injective_iff l.group (fun _ : Fin k => F) z
        (fun _ => R)).mp hJoint).1 i
      let E := originalMovingPantsCut AC X S l (γ i)
      have hEq : ambientComponentImage l.group F (z i) = ambientComponentImage l.group E z₀ :=
        (Set.image_injective.mpr (sourceIsometry (B).surface hc l).injective)
          ((hY i).trans ((hSame i).1.trans hZ₀.symm))
      exact (not_injOn_iff_deck_collision l.group E z₀ hz₀ R).mpr hCollision
        (coreNeighborhood_injective_of_sameImage l.group F E (z i) z₀ (hz i) hz₀ hEq R hInj)
    obtain ⟨ν,q,ι,τ,hτ,hRead,hLen,hRoot⟩ :=
      moving_edge_native_or_crossing_relative_witness A T AC Cuts o X κ ho l RG hg leaf hLeaf
        z hz hY R S hR hS hLength (Or.inl hF)
    exact ⟨o,leaf,ν,q,ι,τ,ho,hLeaf,hτ,hRead,hLen.trans (by linarith),hRoot⟩
  · let L := 2*R+1
    have hL : 0 ≤ L := by dsimp [L]; positivity
    obtain ⟨x,hx,y,hy,hNear⟩ := hClose 1 zero_lt_one
    have hx' : x ∈ range (P i).point := (hSame i).2.symm ▸ hx
    by_cases hOld : β.val ∈ range κ
    · obtain ⟨j,hj⟩ := hOld
      have hij : i ≠ j := fun h => hβNe ((congrArg κ h).trans hj)
      have hy' : y ∈ range (P j).point := (hSame j).2.symm ▸
        (show y ∈ range (originalMovingPantsPiece AC Cuts hg₁ X S (γ j)).point from
          (show γ j = β from Subtype.ext hj).symm ▸ hy)
      obtain ⟨d,a,ℓ,hℓ,hShort,ha,hStart,hEnd,hInj,_,hAvoid⟩ :=
        moving_edge_close_physical_pants_exterior_arc A T AC Cuts o X κ ho l leaf hLeaf z hz hY
          i j hij L ⟨x,hx',y,hy',hNear⟩
      obtain ⟨m,q,ι,τ,hτ,Q,v,b₀,b₁,hm,hRead,hLen,_,hSide,_,_,hRoot,hNew,hCap⟩ :=
        moving_edge_actual_exterior_arc_root_witness_with_complexity A T AC Cuts o X κ ho l RG
          hg₁ leaf hLeaf z hz hY i d a ℓ hℓ ha hStart hEnd hInj hAvoid
      have hm' : m < 3 := by split_ifs at hm <;> omega
      refine ⟨o,leaf,⟨m,hm'⟩,q,ι,τ,ho,hLeaf,hτ,hRead,?_,⟨⟨Q,v,i,b₀,hSide,hRoot,hNew,hCap⟩⟩⟩
      change (∑ e ∈ Finset.univ.filter (· ∉ range ι),H.length (τ e)) ≤ 4*(S+L)
      split_ifs at hLen <;> linarith [hLength i,hLength d]
    · have hNeither (j : Fin k) : β.val ≠ κ j := fun he => hOld ⟨j,he.symm⟩
      obtain ⟨hβLength,V,hV,hVCard⟩ := (H.mem_shortPlanar X 2 S β.val).mp β.property
      have hβSimple := H.planar_simple β.val V hV
      by_cases hDis : ∀ j, Disjoint ((B).curves.trace (A.primitiveEquiv g n X (κ j)))
          ((B).curves.trace (A.primitiveEquiv g n X β.val))
      · let κβ : Fin 1 → H.Primitive g n X := fun _ => β.val
        obtain ⟨oβ,hβMem,_⟩ := T.orbit_partition X κβ
          (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hβSimple)
          (fun a b h => (h (Subsingleton.elim a b)).elim)
        obtain ⟨v,hv,_⟩ := planar_two_cusp_leaf_labels (T.cut oβ) (T.cut_stable oβ) 0 V
          ((T.planarSide_iff oβ X κβ hβMem hg₁ 0 V).mp hV) hVCard
        let bLeaf : Fin 1 → Fin (T.cut oβ).components := fun _ => v
        have hbLeaf (a : Fin 1) : PantsLeafData (T.cut oβ) a (bLeaf a) :=
          (Subsingleton.elim (0 : Fin 1) a) ▸ hv
        have hβSame := originalMovingPants_eq_retained_leaf AC Cuts hg₁ X S β
          oβ κβ hβMem 0 rfl v hv
        obtain ⟨m,q,ι,τ,hm,hτ,hRead,hLen,U,_⟩ :=
          moving_edge_close_disjoint_competitor_original_relative_witness A T AC Cuts RG o X κ ho l hg
            leaf hLeaf β.val V hV hVCard hNeither hDis oβ hβMem bLeaf hbLeaf i L S hS hLength
            hβLength ⟨x,hx',y,hβSame.2.symm ▸ hy,hNear⟩
        exact ⟨o,leaf,⟨m,by omega⟩,q,ι,τ,ho,hLeaf,hτ,hRead,hLen,⟨U⟩⟩
      · obtain ⟨j,hCross⟩ := not_forall.mp hDis
        obtain ⟨ν,q,ι,τ,hτ,hRead,hLen,U⟩ :=
          moving_edge_native_or_crossing_relative_witness A T AC Cuts o X κ ho l RG hg leaf hLeaf
            z hz hY L S hL hS hLength
            (Or.inr ⟨j,β.val,hNeither j,hβSimple,hβLength,
              Set.not_disjoint_iff_nonempty_inter.mp (fun h => hCross h.symm)⟩)
        exact ⟨o,leaf,ν,q,ι,τ,ho,hLeaf,hτ,hRead,hLen,U⟩

include RG in
/-- Every rejected original marked tuple has a genuine augmenting
multicurve with at most two new slots and one bounded non-pants
root in the actual cut. The original ordered waist windows are retained. -/
theorem moving_edge_rejected_original_tuple_numeric_witness
    (hg : 2 ≤ g) (hS : 0 ≤ S) (hR : 0 ≤ R)
    (p : OrderedTuple T (r:=k) X S)
    (hBad : ∃ i, ¬ originalMovingPantsGood AC Cuts (by omega : 1 ≤ g) X S l R
      ⟨p.val.val i,p.val.property.2 i⟩) :
    ∃ (ν : Fin 3) (q : T.Orbit g n (k+ν.val)) (ι : Fin k ↪ Fin (k+ν.val))
      (τ : Fin (k+ν.val) → H.Primitive g n X),
        T.orbitMem q X τ ∧ (∀ j, τ (ι j) = p.val.val j) ∧
        (∑ e ∈ Finset.univ.filter (· ∉ range ι),H.length (τ e)) ≤ 4*(S+(2*R+1)) ∧
        Nonempty (NumericBadRoot (T.cut q) 1) := by
  obtain ⟨o,leaf,ν,q,ι,τ,_,hLeaf,hτ,hRead,hLen,⟨U⟩⟩ :=
    moving_edge_rejected_original_tuple_relative_witness AC Cuts RG X S R l hg hS hR p hBad
  exact ⟨ν,q,ι,τ,hτ,hRead,hLen,moving_edge_actual_root_numeric_marker T o hg leaf hLeaf q ι U.gluing
    U.vertex U.marked U.halfSide U.old_side U.parent U.new_incidence U.euler⟩

include RG in
/-- The literal windowed rejection count is dominated by the finite
marked witness count of actual cuts on the same surface. -/
theorem moving_edge_original_rejected_tuple_count_le
    (hg : 2 ≤ g) (hS : 0 ≤ S) (hR : 0 ≤ R) (I : Fin k → Set ℝ) :
    let E := {p : OrderedTuple T X S // ∀ j, H.length (p.val.val j) ∈ I j}
    (Nat.card {p : E // ¬∀ j,p.val.val.val j ∈
      originalMovingGoodBin AC Cuts (by omega : 1 ≤ g) X S l R (I j)} : ℝ≥0∞) ≤
      movingMarkedWitnessCount T
        (fun _ _ q => Nonempty (NumericBadRoot (T.cut q) 1)) I (4*(S+(2*R+1))) X := by
  dsimp only
  apply rejected_disjoint_tuples_le_moving_marked_witness_count
  intro p hBad
  obtain ⟨i,hi⟩ := not_forall.mp hBad
  have hOrig : ¬originalMovingPantsGood AC Cuts (by omega : 1 ≤ g) X S l R
      ⟨p.val.val.val i,p.val.val.property.2 i⟩ := by
    intro hGood
    exact hi ((mem_originalMovingGoodBin AC Cuts (by omega : 1 ≤ g) X S l R
      (I i) (p.val.val.val i)).mpr ⟨p.property i,p.val.val.property.2 i,hGood⟩)
  obtain ⟨ν,q,ι,τ,hτ,hRead,hLen,hNumeric⟩ :=
    moving_edge_rejected_original_tuple_numeric_witness AC Cuts RG X S R l hg hS hR p.val ⟨i,hOrig⟩
  exact ⟨⟨ν,ι,⟨q,hNumeric⟩⟩,τ,hτ,hRead,hLen⟩

end WP.V5.Stage1.LiteralCutTransplant
