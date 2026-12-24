import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.SingleWaistIsolation
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgePreservedPhysicalCore

/-! The good pants used in appendix K are selected from all original
two-cusp pants with the same upper waist cutoff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set WP.RandomGeometry
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.LeafNeighborhood
open scoped UpperHalfPlane MatrixGroups Classical

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u,v,w,uT} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n : ℕ} (hg : 1 ≤ g) (X : G.Moduli g n (fun _ => 0)) (S : ℝ)

local notation "B" => A.model g n X
local notation "Candidate" => {γ : H.Primitive g n X // γ ∈ H.shortPlanar X 2 S}

include hg in
private theorem originalPantsLeaf_exists (γ : Candidate) :
    ∃ (o : T.Orbit g n 1) (_ : T.orbitMem o X (fun _ : Fin 1 => γ.val))
      (c : Fin (T.cut o).components),
      PantsLeafData (T.cut o) 0 c ∧ (T.cut o).cuspSet {c} = H.planarLabels γ.val := by
  obtain ⟨_,U,hU,hcard⟩ := (H.mem_shortPlanar X 2 S γ.val).mp γ.property
  obtain ⟨o,ho,_⟩ := T.orbit_partition X (fun _ : Fin 1 => γ.val)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => H.planar_simple γ.val U hU)
    (fun i j h => (h (Subsingleton.elim i j)).elim)
  obtain ⟨c,hc,hcusp⟩ := planar_two_cusp_leaf_labels (T.cut o) (T.cut_stable o) 0 U
    ((T.planarSide_iff o X (fun _ : Fin 1 => γ.val) ho hg 0 U).mp hU) hcard
  exact ⟨o,ho,c,hc,by simpa only [HyperbolicCurveGeometry.planarLabels,hU,Option.getD_some] using hcusp⟩

private def originalPantsOrbit (γ : Candidate) : T.Orbit g n 1 :=
  (originalPantsLeaf_exists (T := T) hg X S γ).choose

private theorem originalPantsOrbit_mem (γ : Candidate) :
    T.orbitMem (originalPantsOrbit (T := T) hg X S γ) X (fun _ : Fin 1 => γ.val) :=
  (originalPantsLeaf_exists (T := T) hg X S γ).choose_spec.choose

private def originalPantsVertex (γ : Candidate) :
    Fin (T.cut (originalPantsOrbit (T := T) hg X S γ)).components :=
  (originalPantsLeaf_exists (T := T) hg X S γ).choose_spec.choose_spec.choose

private theorem originalPantsVertex_spec (γ : Candidate) :
    PantsLeafData (T.cut (originalPantsOrbit (T := T) hg X S γ)) 0
      (originalPantsVertex (T := T) hg X S γ) :=
  (originalPantsLeaf_exists (T := T) hg X S γ).choose_spec.choose_spec.choose_spec.1

/-- The actual one-waist cut piece on the indicated two-cusp side. -/
def originalMovingPantsPiece (γ : Candidate) : IntrinsicPiece B :=
  (Cuts.cut (originalPantsOrbit (T := T) hg X S γ) X (fun _ : Fin 1 => γ.val)
    (originalPantsOrbit_mem (T := T) hg X S γ)).piece (originalPantsVertex (T := T) hg X S γ)

theorem originalMovingPants_hasPantsTopology (γ : Candidate) :
    WP.External.PantsCluster.HasPantsTopology (originalMovingPantsPiece AC Cuts hg X S γ).model :=
  WP.Critical.PantsCluster.actual_pants_leaf_hasPantsTopology A T AC Cuts
    (originalPantsOrbit (T := T) hg X S γ) X (fun _ : Fin 1 => γ.val)
    (originalPantsOrbit_mem (T := T) hg X S γ) 0 (originalPantsVertex (T := T) hg X S γ)
    (originalPantsVertex_spec hg X S γ)

theorem originalMovingPants_waist_subset (γ : Candidate) :
    (B).curves.trace (A.primitiveEquiv g n X γ.val) ⊆
      range (originalMovingPantsPiece AC Cuts hg X S γ).point := by
  let o := originalPantsOrbit (T := T) hg X S γ
  let hκ := originalPantsOrbit_mem (T := T) hg X S γ
  let v := originalPantsVertex (T := T) hg X S γ
  let P := originalMovingPantsPiece AC Cuts hg X S γ
  have hF : P.point '' intrinsicBoundary P.model =
      (B).curves.trace (A.primitiveEquiv g n X γ.val) :=
    actual_leaf_boundary_image_eq_waist A T AC Cuts o X (fun _ : Fin 1 => γ.val) hκ (fun _ => v)
      (fun i => (Subsingleton.elim (0 : Fin 1) i) ▸ originalPantsVertex_spec hg X S γ) 0
  rw [← hF]
  exact image_subset_range _ _

/-- A component of a literal one-waist cut with the original pants
interior is the specified original two-cusp leaf. -/
theorem originalMovingPants_leaf_of_eq_interior (γ : Candidate)
    (o : T.Orbit g n 1) (hκ : T.orbitMem o X (fun _ : Fin 1 => γ.val))
    (c : Fin (T.cut o).components)
    (hImage : ((Cuts.cut o X (fun _ : Fin 1 => γ.val) hκ).piece c).point ''
      intrinsicInterior ((Cuts.cut o X (fun _ : Fin 1 => γ.val) hκ).piece c).model =
        (originalMovingPantsPiece AC Cuts hg X S γ).point ''
          intrinsicInterior (originalMovingPantsPiece AC Cuts hg X S γ).model) :
    PantsLeafData (T.cut o) 0 c := by
  have he : o = originalPantsOrbit (T := T) hg X S γ :=
    (T.orbit_partition X (fun _ : Fin 1 => γ.val)
      (fun _ _ _ => Subsingleton.elim _ _) (T.orbit_simple o X _ hκ)
      (fun i j h => (h (Subsingleton.elim i j)).elim)).unique hκ
        (originalPantsOrbit_mem (T := T) hg X S γ)
  subst o
  let C := Cuts.cut (originalPantsOrbit (T := T) hg X S γ) X (fun _ : Fin 1 => γ.val) hκ
  let v := originalPantsVertex (T := T) hg X S γ
  change (C.piece c).point '' intrinsicInterior (C.piece c).model =
    (C.piece v).point '' intrinsicInterior (C.piece v).model at hImage
  obtain ⟨x,hx⟩ := (WP.V5.Stage1.OriginalIntersections.cut_piece_intrinsicInterior_nonempty C c).image
    (C.piece c).point
  have hy : x ∈ (C.piece v).point '' intrinsicInterior (C.piece v).model := hImage ▸ hx
  rw [C.image_eq] at hx hy
  have hEq : v = c := hy.choose_spec.symm.trans hx.choose_spec
  exact hEq ▸ originalPantsVertex_spec hg X S γ

variable (l : SL2Lift (sourceDeck (A.model g n X).surface))
local notation "hc" => AC.complete_domain g n X
local instance : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free (B).surface l

/-- The native cut consists of the one original physical waist. -/
def originalMovingPantsCut (γ : Candidate) : Finset (Classes.Primitive l.group) :=
  {primitiveEquiv (B).surface hc (B).curves l (A.primitiveEquiv g n X γ.val)}

theorem originalMovingPants_chamber (γ : Candidate) :
    ∃ z ∈ cutOpen l.group (originalMovingPantsCut AC X S l γ),
      sourceImage B hc l (originalMovingPantsCut AC X S l γ) z =
        (originalMovingPantsPiece AC Cuts hg X S γ).point ''
          intrinsicInterior (originalMovingPantsPiece AC Cuts hg X S γ).model := by
  let o := originalPantsOrbit (T := T) hg X S γ
  let κ : Fin 1 → H.Primitive g n X := fun _ => γ.val
  let hκ := originalPantsOrbit_mem (T := T) hg X S γ
  have hCut : physicalCut A X κ = {A.primitiveEquiv g n X γ.val} := by
    ext c
    constructor
    · intro h
      obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_singleton_self _
    · intro h
      obtain rfl := Finset.mem_singleton.mp h
      exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
  have hZ := exists_original_component_native_image A T AC o X κ hκ l (Cuts.cut o X κ hκ)
    (originalPantsVertex (T := T) hg X S γ)
  rw [hCut,cutClasses,Finset.map_singleton] at hZ
  obtain ⟨z,hz,hImage⟩ := hZ
  exact ⟨z,hz,hImage⟩

/-- The distance from every other candidate is the infimum of pointwise
distances between the two actual closed regions. -/
def originalMovingPantsGap (γ β : Candidate) : ℝ :=
  sInf {d | ∃ p ∈ range (originalMovingPantsPiece AC Cuts hg X S γ).point,
    ∃ q ∈ range (originalMovingPantsPiece AC Cuts hg X S β).point, dist p q = d}

theorem originalMovingPantsGap_le_dist (γ β : Candidate)
    {p q : (B).surface.Point}
    (hp : p ∈ range (originalMovingPantsPiece AC Cuts hg X S γ).point)
    (hq : q ∈ range (originalMovingPantsPiece AC Cuts hg X S β).point) :
    originalMovingPantsGap AC Cuts hg X S γ β ≤ dist p q := by
  unfold originalMovingPantsGap
  refine csInf_le ?_ ?_
  · refine ⟨0,?_⟩
    rintro d ⟨a,_,b,_,rfl⟩
    exact dist_nonneg
  · exact ⟨p,hp,q,hq,rfl⟩

/-- Paper p. 186. The exterior tube embeds at radius `R`, and every other
original pants of waist at most `S` is at distance strictly larger than `2R`. -/
def originalMovingPantsGood (R : ℝ) (γ : Candidate) : Prop :=
  let F := originalMovingPantsCut AC X S l γ
  let P := originalMovingPantsPiece AC Cuts hg X S γ
  (∃ z ∈ cutOpen l.group F, sourceImage B hc l F z = P.point '' intrinsicInterior P.model ∧
    InjOn (ambientMap l.group F z) (coreNeighborhood l.group F z R)) ∧
  ∀ β : Candidate, γ.val ≠ β.val → 2 * R < originalMovingPantsGap AC Cuts hg X S γ β

/-- Use the same goodness criterion and competitor cutoff in every length bin. -/
def originalMovingGoodBin (R : ℝ) (I : Set ℝ) : Finset (H.Primitive g n X) :=
  (H.shortPlanar X 2 S).filter (fun γ =>
    H.length γ ∈ I ∧ ∃ hγ : γ ∈ H.shortPlanar X 2 S,
      originalMovingPantsGood AC Cuts hg X S l R ⟨γ,hγ⟩)

theorem mem_originalMovingGoodBin (R : ℝ) (I : Set ℝ) (γ : H.Primitive g n X) :
    γ ∈ originalMovingGoodBin AC Cuts hg X S l R I ↔
      H.length γ ∈ I ∧ ∃ hγ : γ ∈ H.shortPlanar X 2 S,
        originalMovingPantsGood AC Cuts hg X S l R ⟨γ,hγ⟩ := by
  rw [originalMovingGoodBin,Finset.mem_filter]
  constructor
  · exact And.right
  · rintro ⟨hI,hγ,hGood⟩
    exact ⟨hγ,hI,hγ,hGood⟩

/-- The waists of distinct good pants really are disjoint on the original
surface. In fact the second pants need only meet the same waist cutoff. -/
theorem originalMovingPantsGood_disjoint (R : ℝ) (hR : 0 ≤ R) (γ β : Candidate)
    (hγ : originalMovingPantsGood AC Cuts hg X S l R γ) (hne : γ.val ≠ β.val) :
    T.disjoint γ.val β.val := by
  apply (AC.disjoint_iff g n X γ.val β.val hne).mpr
  apply Set.disjoint_left.mpr
  intro p hp hq
  have h := (hγ.2 β hne).trans_le (originalMovingPantsGap_le_dist AC Cuts hg X S γ β
    (originalMovingPants_waist_subset AC Cuts hg X S γ hp)
    (originalMovingPants_waist_subset AC Cuts hg X S β hq))
  rw [dist_self] at h
  linarith


/-- A leaf in any actual disjoint cut has precisely the same interior and
closed region as its original one-waist pants. -/
theorem originalMovingPants_eq_retained_leaf (γ : Candidate) {k : ℕ}
    (o : T.Orbit g n k) (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
    (i : Fin k) (hγ : κ i = γ.val) (v : Fin (T.cut o).components)
    (hv : PantsLeafData (T.cut o) i v) :
    let P := originalMovingPantsPiece AC Cuts hg X S γ
    let Q := (Cuts.cut o X κ hκ).piece v
    (Q.point '' intrinsicInterior Q.model = P.point '' intrinsicInterior P.model) ∧
      range Q.point = range P.point := by
  let o₀ := originalPantsOrbit (T := T) hg X S γ
  let κ₀ : Fin 1 → H.Primitive g n X := fun _ => γ.val
  let hκ₀ := originalPantsOrbit_mem (T := T) hg X S γ
  let leaf₀ : Fin 1 → Fin (T.cut o₀).components :=
    fun _ => originalPantsVertex (T := T) hg X S γ
  have hleaf₀ (j : Fin 1) : PantsLeafData (T.cut o₀) j (leaf₀ j) :=
    (Subsingleton.elim (0 : Fin 1) j) ▸ originalPantsVertex_spec hg X S γ
  exact moving_edge_marked_leaf_physical_core_eq_of_local_leaf A T AC Cuts o₀ o X
    κ₀ hκ₀ κ hκ hg (fun _ => i) (fun _ => hγ) leaf₀ hleaf₀ 0 v hv

/-- The original good-pants condition gives the two geometric inputs of
(K.17) on the very same completed regions as the simultaneous cut. -/
theorem originalMovingGood_isolation_of_actual_cut {k : ℕ} (R : ℝ)
    (o : T.Orbit g n k) (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (hMem : ∀ i, κ i ∈ H.shortPlanar X 2 S)
    (hGood : ∀ i, originalMovingPantsGood AC Cuts hg X S l R ⟨κ i,hMem i⟩) :
    let P (i : Fin k) := (Cuts.cut o X κ hκ).piece (leaf i)
    let E (i : Fin k) := originalMovingPantsCut AC X S l ⟨κ i,hMem i⟩
    (∀ i, ∃ z ∈ cutOpen l.group (E i),
      sourceImage B hc l (E i) z = (P i).point '' intrinsicInterior (P i).model ∧
        InjOn (ambientMap l.group (E i) z) (coreNeighborhood l.group (E i) z R)) ∧
      (∀ i j, i ≠ j → ∀ p ∈ range (P i).point, ∀ q ∈ range (P j).point, 2 * R < dist p q) := by
  dsimp only
  let γ (i : Fin k) : Candidate := ⟨κ i,hMem i⟩
  have hSame (i : Fin k) :=
    originalMovingPants_eq_retained_leaf AC Cuts hg X S (γ i) o κ hκ i rfl (leaf i) (hleaf i)
  constructor
  · intro i
    obtain ⟨z,hz,hImage,hInj⟩ := (hGood i).1
    exact ⟨z,hz,hImage.trans (hSame i).1.symm,hInj⟩
  · intro i j hij p hp q hq
    have hne : (γ i).val ≠ (γ j).val := (T.orbit_injective o X κ hκ).ne hij
    exact ((hGood i).2 (γ j) hne).trans_le
      (originalMovingPantsGap_le_dist AC Cuts hg X S (γ i) (γ j)
        ((hSame i).2 ▸ hp) ((hSame j).2 ▸ hq))


/-- The exact geometric failure in (K.11) gives either a non-stabilizing
deck collision of the original exterior tube or a distinct original
competitor with actual points arbitrarily close to the prescribed cutoff. -/
theorem originalMovingPants_not_good_witness (R : ℝ) (γ : Candidate)
    (hBad : ¬ originalMovingPantsGood AC Cuts hg X S l R γ) :
    let F := originalMovingPantsCut AC X S l γ
    let P := originalMovingPantsPiece AC Cuts hg X S γ
    (∃ z ∈ cutOpen l.group F, sourceImage B hc l F z = P.point '' intrinsicInterior P.model ∧
      ∃ (δ : l.group) (x : ℍ), (δ : SL(2,ℝ)) ∉ pieceGroup l.group F z ∧
        Metric.infDist x (pieceDomain l.group F z) < R ∧
        Metric.infDist (δ • x) (pieceDomain l.group F z) < R) ∨
    (∃ β : Candidate, γ.val ≠ β.val ∧ ∀ ε : ℝ, 0 < ε →
      ∃ p ∈ range P.point, ∃ q ∈ range (originalMovingPantsPiece AC Cuts hg X S β).point,
        dist p q < 2 * R + ε) := by
  let F := originalMovingPantsCut AC X S l γ
  let P := originalMovingPantsPiece AC Cuts hg X S γ
  by_cases hE : ∃ z ∈ cutOpen l.group F,
    sourceImage B hc l F z = P.point '' intrinsicInterior P.model ∧
      InjOn (ambientMap l.group F z) (coreNeighborhood l.group F z R)
  · right
    have h := fun hSep : ∀ β : Candidate, γ.val ≠ β.val →
      2 * R < originalMovingPantsGap AC Cuts hg X S γ β => hBad ⟨hE,hSep⟩
    obtain ⟨β,hβ⟩ := not_forall.mp h
    have hne : γ.val ≠ β.val := fun he => hβ (fun hne => (hne he).elim)
    refine ⟨β,hne,fun ε hε => ?_⟩
    let Q := originalMovingPantsPiece AC Cuts hg X S β
    let Distances := {d | ∃ p ∈ range P.point, ∃ q ∈ range Q.point, dist p q = d}
    obtain ⟨p,hp⟩ := WP.Critical.PantsCluster.primitive_trace_nonempty B (A.primitiveEquiv g n X γ.val)
    obtain ⟨q,hq⟩ := WP.Critical.PantsCluster.primitive_trace_nonempty B (A.primitiveEquiv g n X β.val)
    have hN : Distances.Nonempty := ⟨dist p q,p,originalMovingPants_waist_subset AC Cuts hg X S γ hp,
      q,originalMovingPants_waist_subset AC Cuts hg X S β hq,rfl⟩
    have hCutoff : sInf Distances ≤ 2 * R := le_of_not_gt (fun hb => hβ (fun _ => hb))
    obtain ⟨_,⟨p,hp,q,hq,rfl⟩,hd⟩ :=
      exists_lt_of_csInf_lt hN (hCutoff.trans_lt (lt_add_of_pos_right _ hε))
    exact ⟨p,hp,q,hq,hd⟩
  · left
    obtain ⟨z,hz,hY⟩ := originalMovingPants_chamber AC Cuts hg X S l γ
    have hI : ¬ InjOn (ambientMap l.group F z) (coreNeighborhood l.group F z R) :=
      fun hI => hE ⟨z,hz,hY,hI⟩
    exact ⟨z,hz,hY,(not_injOn_iff_deck_collision l.group F z hz R).mp hI⟩

end WP.V5.Stage1.LiteralCutTransplant
