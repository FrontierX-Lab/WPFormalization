import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNMarkedCuffChord
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNSignedCutInsertions

/-! Every directed cut-path insertion belongs to one original lifted
cuff. The genuine original marked ideal chord crosses that list of walls
once each, with no arbitrary labels or repetitions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology SimpleGraph
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis (inFrame)

variable {Γ : SurfaceGroup} {m : ℕ} (cut : Fin m → PSLAxis Γ)

/-- The actual whole lifted line shared by the two chambers of a
directed edge of the original cut tree. -/
def actualOriginCutDartWall (e : (dualGraph Γ cut).Dart) : LiftedWall Γ cut :=
  e.adj.2.choose

/-- The named physical dart wall lies on both original frontiers. -/
theorem actual_origin_cut_dart_wall_frontiers (e : (dualGraph Γ cut).Dart) :
    (actualOriginCutDartWall cut e).val ⊆ frontier (CutTree.componentRegion Γ cut e.fst) ∧
      (actualOriginCutDartWall cut e).val ⊆ frontier (CutTree.componentRegion Γ cut e.snd) :=
  e.adj.2.choose_spec

/-- The set of actual path walls agrees with the set of physical
edges read from the original cut tree. -/
theorem actual_origin_cut_walk_wall_mem_iff_edge (hCut : IsSimpleCut Γ cut)
    (L : LiftedWall Γ cut) {a b : Vertex Γ cut} (hab : a ≠ b)
    (ha : L.val ⊆ frontier (CutTree.componentRegion Γ cut a))
    (hb : L.val ⊆ frontier (CutTree.componentRegion Γ cut b))
    {x y : Vertex Γ cut} (p : (dualGraph Γ cut).Walk x y) :
    L ∈ p.darts.map (actualOriginCutDartWall cut) ↔ s(a,b) ∈ p.edges := by
  change L ∈ p.darts.map (actualOriginCutDartWall cut) ↔
    s(a,b) ∈ p.darts.map Dart.edge
  simp only [List.mem_map]
  constructor
  · rintro ⟨e,he,hL⟩
    refine ⟨e,he,?_⟩
    obtain ⟨hF,hG⟩ := actual_origin_cut_dart_wall_frontiers cut e
    rw [hL] at hF hG
    rcases same_wall_neighbor_pairs Γ cut hCut L e.adj.ne hab hF hG ha hb with h | h
    · change s(e.fst,e.snd) = s(a,b)
      rw [h.1,h.2]
    · change s(e.fst,e.snd) = s(a,b)
      rw [h.1,h.2,Sym2.eq_swap]
  · rintro ⟨e,he,hL⟩
    refine ⟨e,he,?_⟩
    change s(e.fst,e.snd) = s(a,b) at hL
    obtain ⟨hF,hG⟩ := actual_origin_cut_dart_wall_frontiers cut e
    rcases Sym2.eq_iff.mp hL with h | h
    · exact common_wall_unique Γ cut hCut hab (h.1 ▸ hF) (h.2 ▸ hG) ha hb
    · exact common_wall_unique Γ cut hCut hab (h.2 ▸ hG) (h.1 ▸ hF) ha hb

/-- Along a simple original cut path, each actual lifted wall is used
at most once, even when the crossing direction is discarded. -/
theorem actual_origin_cut_path_wall_list_nodup (hCut : IsSimpleCut Γ cut)
    {x y : Vertex Γ cut} (p : (dualGraph Γ cut).Walk x y) (hp : p.IsPath) :
    (p.darts.map (actualOriginCutDartWall cut)).Nodup := by
  have h := hp.isTrail.edges_nodup
  change (p.darts.map Dart.edge).Nodup at h
  change List.Pairwise (· ≠ ·) (p.darts.map (actualOriginCutDartWall cut))
  change List.Pairwise (· ≠ ·) (p.darts.map Dart.edge) at h
  rw [List.pairwise_map] at h ⊢
  apply h.imp
  intro a b hNe hL
  have hA := actual_origin_cut_dart_wall_frontiers cut a
  have hB := actual_origin_cut_dart_wall_frontiers cut b
  rw [←hL] at hB
  apply hNe
  change s(a.fst,a.snd) = s(b.fst,b.snd)
  rcases same_wall_neighbor_pairs Γ cut hCut (actualOriginCutDartWall cut a)
    a.adj.ne b.adj.ne hA.1 hA.2 hB.1 hB.2 with h | h
  · rw [h.1,h.2]
  · rw [h.1,h.2,Sym2.eq_swap]

variable {R : CofiniteSurfaceGroup} (a : PSLAxis R.val) (D : CutSides a)

local notation "C" => (fun _ : Fin 1 => a)
local notation "T" => dualGraph R.val C
local notation "H" => actualSingleCutComponentEquiv R.val a
local notation "uL" => H D.left
local notation "uR" => H D.right

/-- A signed physical SL insertion is attached to the same actual lifted
wall as its original cut dart. This includes both crossing directions. -/
theorem actual_origin_signed_insertion_reads_its_cut_dart_wall
    (hCut : IsSimpleCut R.val C) (rho : Representation R) (Q : SL(2, ℝ))
    (b : (T).Dart) (s : SL(2, ℝ) × ℝ)
    (hs : ActualOriginFNCutDartMatches a D rho Q b s) :
    ∃ (g : Deck R.val) (G : SL(2, ℝ)),
      actualOriginCutDartWall C b = orderedLiftedWall R.val C 0 g ∧
      WP.V5.RootedHolonomy.PositiveFrame.project G = rho.hom g ∧ s.1 = G*Q ∧
      ((s.2 = 1 ∧ g • uL = b.fst ∧ g • uR = b.snd) ∨
        (s.2 = -1 ∧ g • uL = b.snd ∧ g • uR = b.fst)) := by
  obtain ⟨g,G,hG,he,hSign⟩ := hs
  let L := orderedLiftedWall R.val C 0 1
  have hl : L.val ⊆ frontier (CutTree.componentRegion R.val C uL) := by
    rw [actualSingleCutComponentEquiv_region]
    change (fun z : ℍ => (((1 : Deck R.val) : PSL2)) • z) '' range a.axis ⊆ _
    simpa [axisWall] using D.leftFrontier
  have hr : L.val ⊆ frontier (CutTree.componentRegion R.val C uR) := by
    rw [actualSingleCutComponentEquiv_region]
    change (fun z : ℍ => (((1 : Deck R.val) : PSL2)) • z) '' range a.axis ⊆ _
    simpa [axisWall] using D.rightFrontier
  have hL := moveWall_frontier R.val C g L hl
  have hR := moveWall_frontier R.val C g L hr
  dsimp only [L] at hL hR
  rw [moveWall_orderedLiftedWall,mul_one] at hL hR
  obtain ⟨hA,hB⟩ := actual_origin_cut_dart_wall_frontiers C b
  refine ⟨g,G,?_,hG,he,hSign⟩
  rcases hSign with ⟨_,hF,hS⟩ | ⟨_,hF,hS⟩
  · exact common_wall_unique R.val C hCut b.adj.ne hA hB (hF ▸ hL) (hS ▸ hR)
  · exact common_wall_unique R.val C hCut b.adj.ne hA hB (hS ▸ hR) (hF ▸ hL)

variable {n : ℕ} {P : PeripheralSystem R.val n} (ρ : MarkedRepresentation P)

local notation "Δ" => markedImage ρ
local notation "F" => markedImageDeckEquiv ρ
local notation "C′[" b "]" => (fun _ : Fin 1 => b)
local notation "K[" A "]" =>
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) Complex.I

/-- A literal marked ideal arc crosses exactly the represented lifts
of the distinct original physical walls of its directed chamber path. -/
theorem actual_origin_marked_path_wall_list_iff_ideal_crossing
    (hCut : IsSimpleCut R.val C) (b : PSLAxis (Δ)) (hS : IsSimpleCut (Δ) C′[b])
    (E : (T) ≃g dualGraph (Δ) C′[b])
    (hE : ∀ d : Deck R.val, ∀ x : Vertex R.val C, E (d • x) = (F) d • E x)
    (hInc : ∀ (d : Deck R.val) (x : Vertex R.val C),
      (orderedLiftedWall R.val C 0 d).val ⊆ frontier (CutTree.componentRegion R.val C x) ↔
        (orderedLiftedWall (Δ) C′[b] 0 ((F) d)).val ⊆
          frontier (CutTree.componentRegion (Δ) C′[b] (E x)))
    {x y : Vertex R.val C} (p : (T).Walk x y) (hp : p.IsPath)
    (d e : Deck R.val) (hd : d • x = x) (he : e • y = y)
    (hdPar : IsParabolicPSL (d : PSL2)) (hePar : IsParabolicPSL (e : PSL2))
    (l : SL2Lift (Deck (Δ))) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (M N : SL(2, ℝ)) (q r : ℝ) (hq : q ≠ 0) (hr : r ≠ 0)
    (hM : inFrame M (l.equivalence.symm ((F) d)).val = unipotent q ∨
      inFrame M (l.equivalence.symm ((F) d)).val = -unipotent q)
    (hN : inFrame N (l.equivalence.symm ((F) e)).val = unipotent r ∨
      inFrame N (l.equivalence.symm ((F) e)).val = -unipotent r)
    (hP : K[M] ≠ K[N]) (g : Deck R.val) :
    orderedLiftedWall R.val C 0 g ∈ p.darts.map (actualOriginCutDartWall C) ↔
      ∃ z ∈ (orderedLiftedWall (Δ) C′[b] 0 ((F) g)).val, klein z ∈ openSegment ℝ K[M] K[N] := by
  let L := orderedLiftedWall R.val C 0 g
  obtain ⟨u,v,hne,_,_,hu,hv,_⟩ := wall_two_chambers R.val C hCut L
  exact (actual_origin_cut_walk_wall_mem_iff_edge C hCut L hne hu hv p).trans
    (actual_origin_marked_cuff_chord_hits_iff_original_path_edge ρ a b hS E hE hInc g
      hne hu hv p hp d e hd he hdPar hePar l M N q r hq hr hM hN hP)

end WP.V5.Brownian.BC
