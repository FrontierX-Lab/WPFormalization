import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutNativeComponentsBetween
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutWallTransportBetween
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeMarkedSideVertex
import Papers.WP.Proof.Local.WordLines.RawRanges

/-! The two genuine shores of an actual lifted cut axis determine both
original raw half-edge labels in its native downstairs cut descriptor. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WordLines WP.V5.Local.WordMinimum
open WP.V5.Stage1.DisjointCarriers
open WP.External.HyperbolicPacking
open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge Axial Uniqueness
open WP.Geometry.HyperbolicModel.FiniteCut FiniteCut.MarkedCut FiniteCut.RegionCompletion
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicGaussBonnet

section Local

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {m : ℕ} (a : Fin m → PSLAxis Γ) (ha : IsSimpleCut Γ a)
local notation "κ" => prescribedNativeTuple Γ l a
local notation "U" => orderedCut l.group κ
local notation "hTuple" => prescribedNativeTuple_simple_disjoint Γ l a ha

omit [DiscreteTopology l.group] in
/-- Every true lifted wall of the input family is exactly an original
native lift of its corresponding unoriented raw cuff. -/
theorem exists_original_native_axisLift_eq_ordered (i : Fin m) (d : Deck Γ) :
    ∃ g : l.group, axisLift l.group (κ i) g = (orderedLiftedWall Γ a i d).val := by
  let p := nativePrimitiveAxis Γ l (a i)
  let q := Classes.representative l.group (κ i)
  have hRel : conjugateOrInverse q.deck p.deck :=
    (Classes.class_eq_iff l.group q p).mp (Classes.class_representative l.group (κ i))
  obtain ⟨g,hg⟩ := raw_axis_range_deck_translate l.group q p hRel
  let u := l.equivalence.symm d
  refine ⟨u*g,?_⟩
  have hu (z : ℍ) : (u : SL(2,ℝ)) • z = (d : PSL2) • z := by
    rw [← lift_action Γ l u,l.equivalence.apply_symm_apply]
  change (fun z : ℍ => ((u*g : l.group) : SL(2,ℝ)) • z) '' range q.axis =
    (fun z : ℍ => (d : PSL2) • z) '' range p.axis
  rw [hg,image_image]
  congr 1
  funext z
  exact (mul_smul (u : SL(2,ℝ)) (g : SL(2,ℝ)) z).trans (hu _)

private theorem frontier_piece_eq_chamber_between (c : Vertex Γ a) (z : ℍ)
    (hz : z ∈ componentRegion Γ a c) :
    frontier (pieceDomain l.group U z) = frontier (componentRegion Γ a c) := by
  let hz' := (prescribedNativeTuple_cutOpen Γ l a).symm ▸ hz.1
  rw [frontier,frontier,(pieceDomain_closed l.group U z).closure_eq,
    pieceDomain_interior_eq_component l.group U z hz',
    (componentRegion_isOpen Γ a c).interior_eq, pieceDomain,
    prescribedNativeTuple_chamber_eq Γ l a c hz]

omit [DiscreteTopology l.group] in
include ha in
theorem native_chamber_side_iff_affine_sign (i : Fin m) (d : Deck Γ) (g : l.group)
    (hg : axisLift l.group (κ i) g = (orderedLiftedWall Γ a i d).val) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ (c : Vertex Γ a) (z : ℍ),
      z ∈ componentRegion Γ a c →
      (cutLiftSide l.group z (κ i) g = true ↔
        (positiveChamber Γ a (orderedLiftedWall Γ a i d) c ↔ s = -1)) := by
  let L := orderedLiftedWall Γ a i d
  let P := liftFrame l.group (κ i) g
  have hP : L.val = range (conjugateAxis P) := hg.symm.trans (axisLift_eq_normalized l.group (κ i) g)
  obtain ⟨s,hs,hSign⟩ := exists_wallValue_frame_sign Γ a ha L P hP
  refine ⟨s,hs,fun c z hz => ?_⟩
  have hR : (P⁻¹ • z).re ≠ 0 := by
    intro h0
    obtain ⟨t,ht⟩ := (mem_range_axis_iff (P⁻¹ • z)).mpr h0
    have hEq := congrArg (P • ·) ht
    have hMem : z ∈ L.val := by
      rw [hP]
      exact ⟨t,by simpa only [conjugateAxis,smul_inv_smul] using hEq⟩
    exact ((mem_cutOpen_iff_wallValue Γ a z).mp hz.1 L) ((wallValue_eq_zero_iff Γ a L z).mpr hMem)
  have hLocal : positiveChamber Γ a L c ↔ (0 < wallValue Γ a L z) := by
    refine ⟨?_,fun h => ⟨z,hz,h⟩⟩
    rintro ⟨w,hw,h⟩
    exact (same_wall_sign_of_component Γ a L c hw hz).mp h
  have hCut : cutLiftSide l.group z (κ i) g = decide ((P⁻¹ • z).re < 0) := by
    apply decide_eq_decide.mpr
    exact boundaryAffine_neg_iff P z
  rw [hCut,decide_eq_true_eq,hLocal,hSign]
  rcases hs with hs | hs
  · simp only [hs,one_mul,show (1 : ℝ) ≠ -1 by norm_num,iff_false]
    exact ⟨fun h => h.not_gt,fun h => lt_of_le_of_ne (le_of_not_gt h) hR⟩
  · simp only [hs,neg_one_mul,neg_pos,iff_true]

omit [DiscreteTopology l.group] in
include ha in
/-- In each native shore label there is an actual chamber incident to
the specified genuine lifted cuff. -/
theorem exists_original_native_chamber_side (i : Fin m) (d : Deck Γ) (g : l.group)
    (hg : axisLift l.group (κ i) g = (orderedLiftedWall Γ a i d).val) (s : Bool) :
    ∃ (c : Vertex Γ a) (z : ℍ), z ∈ componentRegion Γ a c ∧
      (orderedLiftedWall Γ a i d).val ⊆ frontier (componentRegion Γ a c) ∧
      cutLiftSide l.group z (κ i) g = s := by
  obtain ⟨r,_,hSign⟩ := native_chamber_side_iff_affine_sign Γ l a ha i d g hg
  obtain ⟨c,hInc,hC⟩ := exists_chamber_with_positiveChamber_iff Γ a ha (orderedLiftedWall Γ a i d)
    (if s then r = -1 else ¬ r = -1)
  obtain ⟨z,hz⟩ := componentRegion_nonempty Γ a c
  refine ⟨c,z,hz,hInc,?_⟩
  cases s
  · have hn : ¬ cutLiftSide l.group z (κ i) g = true := by
      intro ht
      have hR := (hSign c z hz).mp ht
      by_cases h : r = -1
      · exact (hC.mp (hR.mpr h)) h
      · exact h (hR.mp (hC.mpr h))
    simpa only [Bool.not_eq_true] using hn
  · exact (hSign c z hz).mpr hC

include ha in
/-- The raw shore label is the native factory vertex of any actual point
on that shore of a genuine incident chamber. -/
theorem original_sideVertex_eq_factoryVertex_of_ordered (i : Fin m) (d : Deck Γ) (g : l.group)
    (hg : axisLift l.group (κ i) g = (orderedLiftedWall Γ a i d).val)
    (c : Vertex Γ a) (z : ℍ) (hz : z ∈ componentRegion Γ a c)
    (hInc : (orderedLiftedWall Γ a i d).val ⊆ frontier (componentRegion Γ a c)) (j : Fin 2)
    (hj : cutLiftSide l.group z (κ i) g = finTwoEquiv j) :
    sideVertex l.group κ (hTuple).1 (hTuple).2.1 (hTuple).2.2 (i,j) =
      factoryVertex l.group U z ((prescribedNativeTuple_cutOpen Γ l a).symm ▸ hz.1) := by
  have h := original_sideVertex_of_lift l.group κ (hTuple).1 (hTuple).2.1 (hTuple).2.2 i g z
    ((prescribedNativeTuple_cutOpen Γ l a).symm ▸ hz.1) (by
      rw [hg,frontier_piece_eq_chamber_between Γ l a c z hz]
      exact hInc)
  rwa [hj,finTwoEquiv.symm_apply_apply] at h

end Local

end WP.V5.Local.CutTree
