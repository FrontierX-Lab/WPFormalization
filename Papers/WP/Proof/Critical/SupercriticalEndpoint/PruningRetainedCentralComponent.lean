import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedRootMass
import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeMassPartition.Mask
import Mathlib.Combinatorics.SimpleGraph.Star

/-! Q.6 contraction of the original cut tree along the high-rate edges. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.PruningRetainedGoodEvent
open Set Finset WP.External WP.RandomGeometry.PlanarCut WP.V5.Stage1.RootLeafIsolation

section CutTree

variable {n r : ℕ} (D : MulticurveCutData n r)
  (U : Fin r → Finset (Fin D.components)) (E : Finset (Fin r))

/-- The graph whose edges are exactly the original edges outside the
retained set. Its connected components are the high-rate components. -/
def highCutGraph : SimpleGraph (Fin D.components) :=
  (graph D).deleteEdges (edgePair D '' (↑E : Set (Fin r)))

private theorem reachable_after_deleting_one
    (hside : ∀ e, D.IsSide e (U e)) (e : Fin r) {a b : Fin D.components}
    (hm : a ∈ U e ↔ b ∈ U e) :
    ((graph D).deleteEdges {edgePair D e}).Reachable a b := by
  classical
  let W := if a ∈ U e then U e else Finset.univ \ U e
  have hconn : D.ConnectedWithin W := by
    dsimp only [W]
    split_ifs
    · exact (hside e).2.2.2.1
    · exact (hside e).2.2.2.2
  have ha : a ∈ W := by by_cases hs : a ∈ U e <;> simp [W, hs]
  have hb : b ∈ W := by by_cases hs : a ∈ U e <;> simp [W, hs, ← hm]
  have hW : ∀ x ∈ W, ∀ y ∈ W, (x ∈ U e ↔ y ∈ U e) := by
    intro x hx y hy
    by_cases hs : a ∈ U e
    · simp only [W, ite_eq_left hs] at hx hy
      exact iff_of_true hx hy
    · simp only [W, ite_eq_right hs] at hx hy
      exact iff_of_false (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).2
  have hwalk := hconn.2 a ha b hb
  clear hb hm
  rw [SimpleGraph.reachable_iff_reflTransGen]
  induction hwalk with
  | refl => exact .refl
  | @tail x y _ hadj ih =>
    by_cases hxy : x = y
    · subst y
      exact ih
    obtain ⟨hx, hy, f, hf⟩ := hadj
    apply ih.tail
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨⟨hxy, f, hf⟩, ?_⟩
    intro hcross
    have heq : s(x, y) = edgePair D e := Set.mem_singleton_iff.mp hcross
    have hEnds := hW x hx y hy
    have hh := side_crossing D e (U e) (hside e)
    rcases Sym2.eq_iff.mp heq with ⟨he₀, he₁⟩ | ⟨he₀, he₁⟩ <;>
      rw [he₀, he₁] at hEnds <;> unfold Xor at hh <;> tauto

/-- On the original cut tree, two vertices are connected by high edges
exactly when no retained edge separates them. -/
theorem highCutGraph_reachable_iff
    (hc : D.ConnectedWithin univ) (hside : ∀ e, D.IsSide e (U e)) (a b : Fin D.components) :
    (highCutGraph D E).Reachable a b ↔ ∀ e ∈ E, (a ∈ U e ↔ b ∈ U e) := by
  classical
  constructor
  · intro h e he
    have hs : ({edgePair D e} : Set _) ⊆ edgePair D '' (↑E : Set (Fin r)) :=
      Set.singleton_subset_iff.mpr ⟨e, he, rfl⟩
    have hw : ((graph D).deleteEdges {edgePair D e}).Reachable a b :=
      h.mono (SimpleGraph.deleteEdges_anti hs)
    clear h
    rw [SimpleGraph.reachable_iff_reflTransGen] at hw
    induction hw with
    | refl => exact Iff.rfl
    | tail _ hadj ih => exact ih.trans (mem_iff_of_adj_delete D e (U e) (hside e) hadj)
  · intro h
    have htree := graph_isTree D hc (fun e => ⟨U e, hside e⟩)
    obtain ⟨p, hp, huniq⟩ := htree.existsUnique_path a b
    refine ⟨p.toDeleteEdges _ ?_⟩
    intro e he hmem
    obtain ⟨f, hf, rfl⟩ := hmem
    obtain ⟨q⟩ := reachable_after_deleting_one D U hside f (h f hf)
    let s := (q.toPath : ((graph D).deleteEdges {edgePair D f}).Walk a b)
    let hle := (graph D).deleteEdges_le ({edgePair D f} : Set _)
    have hpq : s.mapLe hle = p := huniq _ (q.toPath.isPath.mapLe hle)
    have hq : edgePair D f ∈ s.edges := by
      rw [← SimpleGraph.Walk.edges_mapLe_eq_edges hle, hpq]
      exact he
    have hq' := s.edges_subset_edgeSet hq
    rw [SimpleGraph.edgeSet_deleteEdges] at hq'
    exact hq'.2 (Set.mem_singleton _)

/-- The high-edge component containing the original genus root. -/
def centralHighVertices (root : Fin D.components) : Finset (Fin D.components) := by
  classical
  exact univ.filter ((highCutGraph D E).Reachable root)

/-- The central component is the complement of the retained descendant
sides, even when a retained side has several original vertices. -/
theorem centralHighVertices_eq_complement
    (hc : D.ConnectedWithin univ) (hside : ∀ e, D.IsSide e (U e))
    (root : Fin D.components) (hroot : ∀ e ∈ E, root ∉ U e) :
    centralHighVertices D E root = Finset.univ \ E.biUnion U := by
  classical
  ext v
  simp only [centralHighVertices, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, Finset.mem_biUnion]
  rw [highCutGraph_reachable_iff D U E hc hside]
  exact ⟨fun h ⟨e, he, hve⟩ => hroot e he ((h e he).mpr hve),
    fun h e he => iff_of_false (hroot e he) (fun hv => h ⟨e, he, hv⟩)⟩

/-- When the retained sides are incomparable, their original vertex
sets are pairwise disjoint. -/
theorem disjoint_retained_sides (hside : ∀ e, D.IsSide e (U e))
    (root : Fin D.components) (hroot : ∀ e ∈ E, root ∉ U e)
    (hnest : ∀ e ∈ E, ∀ f ∈ E, ¬ U e ⊂ U f) :
    ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Disjoint (U e) (U f) := by
  classical
  intro e he f hf hef
  apply Finset.disjoint_left.mpr
  intro c hce hcf
  by_cases hv : D.edgeVertex (f, 0) ∈ U e
  · have hv' := (side_mem_iff_of_ne D e f (U e) (hside e) hef.symm).mp hv
    have hi : f ∈ D.internalEdges (U e) := mem_filter.mpr ⟨mem_univ _, hv, hv'⟩
    have hsub := side_subset_of_internal_edge D root f e (U f) (U e)
      (hside f) (hside e) (hroot f hf) (hroot e he) hi
    exact hnest f hf e he (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, distinct_sides_ne D f e (U f) (U e) (hside f) (hside e) hef.symm⟩)
  · have hsub : U e ⊆ U f := by
      intro z hz
      have hp := (hside e).2.2.2.1.2 c hce z hz
      exact (side_mem_iff_along_avoiding D f (U f) (U e) (hside f) (Or.inl hv) hp).mp hcf
    exact hnest e he f hf (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, distinct_sides_ne D e f (U e) (U f) (hside e) (hside f) hef⟩)

/-- Each retained planar side is exactly the high-edge component of its
child endpoint. -/
theorem retained_child_high_reachable_iff
    (hc : D.ConnectedWithin univ) (hside : ∀ e, D.IsSide e (U e))
    (root : Fin D.components) (hroot : ∀ e ∈ E, root ∉ U e)
    (hnest : ∀ e ∈ E, ∀ f ∈ E, ¬ U e ⊂ U f)
    (e : Fin r) (he : e ∈ E) (v : Fin D.components) :
    (highCutGraph D E).Reachable (childEnd D U e) v ↔ v ∈ U e := by
  have hchild := (child_mem_parent_not D U hside e).1
  rw [highCutGraph_reachable_iff D U E hc hside]
  refine ⟨fun h => (h e he).mp hchild, fun hv f hf => ?_⟩
  by_cases hfe : f = e
  · subst f
    exact iff_of_true hchild hv
  · have hd := Finset.disjoint_left.mp (disjoint_retained_sides D U E hside root hroot hnest
      e he f hf (Ne.symm hfe))
    exact iff_of_false (hd hchild) (hd hv)

private theorem retained_parent_high_reachable
    (hc : D.ConnectedWithin univ) (hside : ∀ e, D.IsSide e (U e))
    (root : Fin D.components) (hroot : ∀ e ∈ E, root ∉ U e)
    (hnest : ∀ e ∈ E, ∀ f ∈ E, ¬ U e ⊂ U f) (e : Fin r) (he : e ∈ E) :
    (highCutGraph D E).Reachable root (parentEnd D U e) := by
  apply (highCutGraph_reachable_iff D U E hc hside _ _).mpr
  intro f hf
  apply iff_of_false (hroot f hf)
  obtain ⟨hchild, hparent⟩ := child_mem_parent_not D U hside e
  by_cases hfe : f = e
  · subst f
    exact hparent
  · intro hm
    have hNo := Finset.disjoint_left.mp
      (disjoint_retained_sides D U E hside root hroot hnest e he f hf (Ne.symm hfe)) hchild
    have hSame := side_mem_iff_of_ne D f e (U f) (hside f) (Ne.symm hfe)
    rcases parent_child_endpoints D U e with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb] at hSame
      exact hNo (hSame.mp hm)
    · rw [ha, hb] at hSame
      exact hNo (hSame.mpr hm)

/-- Contract the high-edge components, using the original retained edges
to define the adjacency of the components. -/
def contractedRetainedGraph : SimpleGraph (highCutGraph D E).ConnectedComponent where
  Adj a b := a ≠ b ∧ ∃ e ∈ E,
    ((highCutGraph D E).connectedComponentMk (D.edgeVertex (e, 0)) = a ∧
      (highCutGraph D E).connectedComponentMk (D.edgeVertex (e, 1)) = b) ∨
    ((highCutGraph D E).connectedComponentMk (D.edgeVertex (e, 0)) = b ∧
      (highCutGraph D E).connectedComponentMk (D.edgeVertex (e, 1)) = a)
  symm := ⟨by
    rintro a b ⟨h, e, he, hh | hh⟩
    · exact ⟨h.symm, e, he, Or.inr hh⟩
    · exact ⟨h.symm, e, he, Or.inl hh⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The actual contraction is a star centered at the component of the
original root, with distinct leaves indexed by the retained edges. -/
theorem contractedRetainedGraph_star
    (hc : D.ConnectedWithin univ) (hside : ∀ e, D.IsSide e (U e))
    (root : Fin D.components) (hroot : ∀ e ∈ E, root ∉ U e)
    (hnest : ∀ e ∈ E, ∀ f ∈ E, ¬ U e ⊂ U f) :
    contractedRetainedGraph D E = SimpleGraph.starGraph
      ((highCutGraph D E).connectedComponentMk root) ∧
    Set.InjOn (fun e => (highCutGraph D E).connectedComponentMk (childEnd D U e))
      (↑E : Set (Fin r)) := by
  classical
  let p := (highCutGraph D E).connectedComponentMk
  let leaf := fun e => p (childEnd D U e)
  have hChild (e : Fin r) (he : e ∈ E) (v : Fin D.components) :
      leaf e = p v ↔ v ∈ U e :=
    SimpleGraph.ConnectedComponent.eq.trans
      (retained_child_high_reachable_iff D U E hc hside root hroot hnest e he v)
  have hCover (a : (highCutGraph D E).ConnectedComponent) (hne : a ≠ p root) :
      ∃ e ∈ E, a = leaf e := by
    refine SimpleGraph.ConnectedComponent.ind
      (β := fun v => v ≠ p root → ∃ e ∈ E, v = leaf e) ?_ a hne
    intro v hv
    by_cases h : ∃ e ∈ E, v ∈ U e
    · obtain ⟨e, he, hm⟩ := h
      exact ⟨e, he, ((hChild e he v).mpr hm).symm⟩
    · exfalso
      apply hv
      exact (SimpleGraph.ConnectedComponent.sound
        ((highCutGraph_reachable_iff D U E hc hside root v).mpr
          (fun e he => iff_of_false (hroot e he) (fun hm => h ⟨e, he, hm⟩)))).symm
  have hEnds (e : Fin r) (he : e ∈ E) :
      (p (D.edgeVertex (e, 0)) = p root ∧ p (D.edgeVertex (e, 1)) = leaf e) ∨
      (p (D.edgeVertex (e, 0)) = leaf e ∧ p (D.edgeVertex (e, 1)) = p root) := by
    have hP := (SimpleGraph.ConnectedComponent.sound
      (retained_parent_high_reachable D U E hc hside root hroot hnest e he)).symm
    rcases parent_child_endpoints D U e with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨(congrArg p ha).trans hP, congrArg p hb⟩
    · exact Or.inr ⟨congrArg p hb, (congrArg p ha).trans hP⟩
  refine ⟨?_, ?_⟩
  · ext a b
    rw [SimpleGraph.starGraph_adj]
    change (_ ∧ ∃ e ∈ E, (p (D.edgeVertex (e, 0)) = a ∧ p (D.edgeVertex (e, 1)) = b) ∨
      (p (D.edgeVertex (e, 0)) = b ∧ p (D.edgeVertex (e, 1)) = a)) ↔
      a ≠ b ∧ (a = p root ∨ b = p root)
    constructor
    · rintro ⟨hab, e, he, h | h⟩
      · rcases hEnds e he with hend | hend
        · exact ⟨hab, Or.inl (h.1.symm.trans hend.1)⟩
        · exact ⟨hab, Or.inr (h.2.symm.trans hend.2)⟩
      · rcases hEnds e he with hend | hend
        · exact ⟨hab, Or.inr (h.1.symm.trans hend.1)⟩
        · exact ⟨hab, Or.inl (h.2.symm.trans hend.2)⟩
    · rintro ⟨hab, ha | hb⟩
      · subst a
        obtain ⟨e, he, rfl⟩ := hCover b hab.symm
        exact ⟨hab, e, he, hEnds e he⟩
      · subst b
        obtain ⟨e, he, rfl⟩ := hCover a hab
        exact ⟨hab, e, he, (hEnds e he).symm⟩
  · intro e he f hf h
    by_contra hne
    have hm := (hChild e he (childEnd D U f)).mp h
    have hNo := Finset.disjoint_left.mp
      (disjoint_retained_sides D U E hside root hroot hnest e he f hf hne) hm
    exact hNo (child_mem_parent_not D U hside f).1

end CutTree

section OriginalWP

universe u v w z

open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.NativeRetainedStar
open WP.V5.Stage1.OriginalNativeMassPartition

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (kappa : Fin k → H.Primitive g n X) (ho : T.orbitMem o X kappa)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance highMassDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance highMassFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)
local notation "pieces" => CutComponentRealization.piece (Cuts.cut o X kappa ho)

set_option maxHeartbeats 1500000 in
-- The same canonical trimmed areas occur on both sides of the partition.
/-- The sum over the actual high-edge component of the root agrees with
the retained root mass parameter. -/
theorem native_retained_central_component_mass_eq
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      (pieces c).point '' intrinsicInterior (pieces c).model)
    (U : Fin k → Finset (Fin (T.cut o).components)) (root : Fin (T.cut o).components)
    (b tau : ℝ) (hlength : ∀ c ∈ F, Classes.length l.group c < b)
    (hside : ∀ e, (T.cut o).IsSide e (U e))
    (hroot : ∀ e, root ∉ U e)
    (hnest : let K := actualTrimmedAmbient l.group F b
      let E := retainedSourceEdges A T AC o X kappa l p U K b tau
      ∀ e ∈ E, ∀ f ∈ E, ¬ U e ⊂ U f) :
    let K := actualTrimmedAmbient l.group F b
    let E := retainedSourceEdges A T AC o X kappa l p U K b tau
    let mass := fun c => (ConvexDomain.canonicalArea (pieceGroup l.group F (p c))
      (pieceDomain l.group F (p c)) ((closedPieceAmbientMap l.group F (p c)) ⁻¹' K)).toReal
    (∑ c ∈ centralHighVertices (T.cut o) E root, mass c) =
      nativeRetainedRootMass A T AC o X kappa l p U b tau := by
  classical
  let K := actualTrimmedAmbient l.group F b
  let E := retainedSourceEdges A T AC o X kappa l p U K b tau
  let area := fun c => ConvexDomain.canonicalArea (pieceGroup l.group F (p c))
    (pieceDomain l.group F (p c)) ((closedPieceAmbientMap l.group F (p c)) ⁻¹' K)
  have hconnected := T.cut_connected o
  have hroot' (e : Fin k) (_ : e ∈ E) : root ∉ U e := hroot e
  have hParts := original_native_trimmed_mass_partition A T AC o X kappa ho l
    (Cuts.cut o X kappa ho) p hp hY b hlength
  have hSum : ∑ c, area c = OrbitSurface.area l.group K := hParts.1
  have hSumReal : ∑ c, (area c).toReal = (OrbitSurface.area l.group K).toReal := hParts.2
  have hf : OrbitSurface.area l.group univ ≠ ⊤ := source_lift_finite_area (B).surface hc l
  have hfinite (c : Fin (T.cut o).components) : area c ≠ ⊤ := by
    apply ne_top_of_le_ne_top hf
    apply (le_trans ?_ (MeasureTheory.measure_mono (Set.subset_univ K)))
    rw [← hSum]
    exact Finset.single_le_sum (f := area) (fun _ _ => zero_le) (Finset.mem_univ c)
  have hSelected : selectedNativeCapMass A T AC o X kappa l p U K b tau =
      ∑ c ∈ E.biUnion U, (area c).toReal := by
    rw [Finset.sum_biUnion (disjoint_retained_sides (T.cut o) U E hside root hroot' hnest)]
    unfold selectedNativeCapMass
    apply Finset.sum_congr rfl
    intro e _
    exact ENNReal.toReal_sum (fun c _ => hfinite c)
  change (∑ c ∈ centralHighVertices (T.cut o) E root, (area c).toReal) = _
  rw [centralHighVertices_eq_complement (T.cut o) U E hconnected hside root hroot']
  change (∑ c ∈ Finset.univ \ E.biUnion U, (area c).toReal) =
    (OrbitSurface.area l.group K).toReal - selectedNativeCapMass A T AC o X kappa l p U K b tau
  rw [hSelected, ← hSumReal]
  exact eq_sub_of_add_eq (Finset.sum_sdiff (Finset.subset_univ (E.biUnion U)))

set_option maxHeartbeats 2000000 in
-- The same chamber family is used in the actual trimmed area and graph conclusions.
/-- On the Q.6 event, the contracted graph is a star and the summed
trimmed mass of its actual central component is the original retained
root mass, at least half the total trimmed area. -/
theorem actual_retained_central_component_mass_and_star (C : CollarGeometry G H T)
    (hg : 17 ≤ g) (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      (pieces c).point '' intrinsicInterior (pieces c).model)
    (U : Fin k → Finset (Fin (T.cut o).components)) (root : Fin (T.cut o).components)
    (hgenus : 0 < (T.cut o).genus root) (b tau delta : ℝ) (hb : 0 ≤ b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hbπ : b ≤ Real.pi / 3) (hδ : delta ≤ b / 4)
    (hcollar : delta < 2 * Real.arsinh 1) (hlen : ∀ e, H.length (kappa e) ≤ delta)
    (hside : ∀ e, (T.cut o).IsSide e (U e)) (hgen : ∀ e, (T.cut o).SideGenus (U e) 0)
    (hlabel : ∀ e, H.planarSide (kappa e) = some ((T.cut o).cuspSet (U e)))
    (hbad : X ∉ retainedBudgetBadEvent T g n tau delta) :
    let K := actualTrimmedAmbient l.group F b
    let E := retainedSourceEdges A T AC o X kappa l p U K b tau
    let mass := fun c => (ConvexDomain.canonicalArea (pieceGroup l.group F (p c))
      (pieceDomain l.group F (p c)) ((closedPieceAmbientMap l.group F (p c)) ⁻¹' K)).toReal
    let A₀ := ∑ c ∈ centralHighVertices (T.cut o) E root, mass c
    contractedRetainedGraph (T.cut o) E = SimpleGraph.starGraph
      ((highCutGraph (T.cut o) E).connectedComponentMk root) ∧
    A₀ = nativeRetainedRootMass A T AC o X kappa l p U b tau ∧
    (OrbitSurface.area l.group K).toReal / 2 ≤ A₀ := by
  classical
  let K := actualTrimmedAmbient l.group F b
  let E := retainedSourceEdges A T AC o X kappa l p U K b tau
  have hnest := (actual_retained_sides_incomparable_and_area_le_half T A AC Cuts o X kappa ho l
    C hg p hp hY U b tau delta hb hsmall hbπ hδ hcollar hlen hside hgen hlabel hbad).1
  have hconnected := T.cut_connected o
  have hroot (e : Fin k) : root ∉ U e :=
    root_not_mem_planar_side (T.cut o) hconnected (fun f => ⟨U f, hside f⟩) root hgenus
      e (U e) (hside e) (hgen e)
  have hStar := (contractedRetainedGraph_star (T.cut o) U E hconnected hside root (fun e _ => hroot e) hnest).1
  have hlength : ∀ c ∈ F, Classes.length l.group c < b := by
    intro c hcF
    obtain ⟨gamma, hgamma, rfl⟩ := Finset.mem_map.mp hcF
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hgamma
    simp only [Equiv.toEmbedding_apply]
    rw [CoherentLift.primitiveEquiv_length, A.length_eq]
    linarith [H.length_pos (kappa e), hlen e]
  have hMass := native_retained_central_component_mass_eq A T AC Cuts o X kappa ho l
    p hp hY U root b tau hlength hside hroot hnest
  refine ⟨hStar, hMass, ?_⟩
  rw [hMass]
  exact native_retained_root_mass_ge_half_of_not_mem A T AC Cuts o X kappa ho l
    (by omega) p hp hY U b tau delta hb hsmall hbπ hδ hlen hside hgen hlabel hbad

end OriginalWP

end WP.V5.Stage1.PruningRetainedGoodEvent
