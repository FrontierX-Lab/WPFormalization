import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.Centres

/-! An explicit finite length ENVELOPE using only the finite marked patch.
A simple actual interior path has fewer than associatedCount vertices; its
midpoint-to-midpoint segments are bounded by the finite all-legs sum. -/
noncomputable section
set_option maxHeartbeats 4000000
open MeasureTheory Set
namespace WP.V5.Brownian.BC.DecorationPath
open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

lemma finite_reachable_distance_bound {V E : Type*} [Fintype V] [PseudoMetricSpace E]
    (G : SimpleGraph V) (f : V → E) (L : ℝ) (hL : 0≤L)
    (he : ∀ i j, G.Adj i j → dist (f i) (f j)≤L)
    (i j : V) (hr : G.Reachable i j) : dist (f i) (f j)≤(Fintype.card V : ℝ)*L := by
  classical
  obtain ⟨w⟩ := hr
  let p := w.bypass
  have hp : p.IsPath := w.bypass_isPath
  have hb := dist_le_range_sum_of_dist_le (f := fun n => f (p.getVert n)) (d := fun _ => L) p.length
    (fun {k} hk => he _ _ (p.adj_getVert_succ hk))
  simp only [SimpleGraph.Walk.getVert_zero,SimpleGraph.Walk.getVert_length,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp.length_lt.le) hL)

def sideMidpoint (p : PatchShape) (x : Coordinates p.shape) (i : InteriorIndex p) (a : Fin 3) : Triangle :=
  triangleSide a (interiorCentre p x i a)
def referencePoint (p : PatchShape) (x : Coordinates p.shape) (i : InteriorIndex p) : Triangle :=
  sideMidpoint p x i 0

def legSum (p : PatchShape) (x : Coordinates p.shape) : ℝ :=
  ∑ i : InteriorIndex p, ∑ a : Fin 3, dist (referencePoint p x i).val (sideMidpoint p x i a).val

lemma legSum_nonneg (p : PatchShape) (x : Coordinates p.shape) : 0≤legSum p x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg

lemma leg_le_sum (p : PatchShape) (x : Coordinates p.shape) (i : InteriorIndex p) (a : Fin 3) :
    dist (referencePoint p x i).val (sideMidpoint p x i a).val≤legSum p x := by
  classical
  apply (Finset.single_le_sum (f := fun a : Fin 3 =>
    dist (referencePoint p x i).val (sideMidpoint p x i a).val) (fun _ _ => dist_nonneg) (Finset.mem_univ a)).trans
  exact Finset.single_le_sum (f := fun i : InteriorIndex p => ∑ a : Fin 3,
    dist (referencePoint p x i).val (sideMidpoint p x i a).val)
    (fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (Finset.mem_univ i)

lemma glue_centres (c : Code) (v w : Vertex c) (a b : Fin 3)
    (hp : AdjacentSides c v a w b) :
    GluePair c (v,triangleSide a (vertexCentre c v a)) (w,triangleSide b (vertexCentre c w b)) := by
  refine Or.inl ⟨v,w,a,b,vertexCentre c v a,hp,rfl,?_⟩
  congr 2
  ring

lemma actual_midpoints_identified (g : GraftedData) (R : GraftMetricRegularity g)
    (i j : InteriorIndex g.patch) (a b : Fin 3)
    (hp : indexedPaired g.patch.shape (interiorEmbedding g.patch i) a (interiorEmbedding g.patch j) b) :
    graftPiece g R (Sum.inl i) (sideMidpoint g.patch g.angles i a)=
      graftPiece g R (Sum.inl j) (sideMidpoint g.patch g.angles j b) := by
  have h := (actual_Paired_indexed (⟨g.patch.shape,g.angles⟩ : FiniteTree) _ _ _ _).mpr hp
  have he (k : InteriorIndex g.patch) (r : Fin 3) : sideMidpoint g.patch g.angles k r=
      triangleSide r (vertexCentre (patchCode g) (patchVertex g k) r) := by
    rw [sideMidpoint,←actual_interior_centre]
    rfl
  rw [he i a,he j b]
  apply projection_eq_of_glue g R
  rcases h with h | h
  · exact Or.inl (Or.inl ⟨i,j,_,_,rfl,rfl,glue_centres _ _ _ _ _ h⟩)
  · exact Or.inr (Or.inl ⟨j,i,_,_,rfl,rfl,glue_centres _ _ _ _ _ h⟩)

lemma adjacent_reference_distance_le (g : GraftedData) (R : GraftMetricRegularity g)
    (i j : InteriorIndex g.patch) (h : InteriorPair g.patch i j) :
    dist (graftPiece g R (Sum.inl i) (referencePoint g.patch g.angles i))
      (graftPiece g R (Sum.inl j) (referencePoint g.patch g.angles j))≤2*legSum g.patch g.angles := by
  obtain ⟨a,b,hp⟩ := h
  have he := actual_midpoints_identified g R i j a b hp
  calc
    _ ≤ dist (graftPiece g R (Sum.inl i) (referencePoint g.patch g.angles i))
          (graftPiece g R (Sum.inl i) (sideMidpoint g.patch g.angles i a))+
        dist (graftPiece g R (Sum.inl i) (sideMidpoint g.patch g.angles i a))
          (graftPiece g R (Sum.inl j) (referencePoint g.patch g.angles j)) := dist_triangle _ _ _
    _ = dist (graftPiece g R (Sum.inl i) (referencePoint g.patch g.angles i))
          (graftPiece g R (Sum.inl i) (sideMidpoint g.patch g.angles i a))+
        dist (graftPiece g R (Sum.inl j) (sideMidpoint g.patch g.angles j b))
          (graftPiece g R (Sum.inl j) (referencePoint g.patch g.angles j)) := by rw [he]
    _ ≤ dist (referencePoint g.patch g.angles i).val (sideMidpoint g.patch g.angles i a).val+
        dist (referencePoint g.patch g.angles j).val (sideMidpoint g.patch g.angles j b).val := by
      apply add_le_add (piece_dist_le g R _ _ _)
      rw [dist_comm]
      exact piece_dist_le g R _ _ _
    _ ≤ 2*legSum g.patch g.angles := by
      linarith [leg_le_sum g.patch g.angles i a,leg_le_sum g.patch g.angles j b]

lemma all_reference_distance_le (g : GraftedData) (R : GraftMetricRegularity g)
    (hx : PatchCutRules g.patch g.angles) (i j : InteriorIndex g.patch) :
    dist (graftPiece g R (Sum.inl i) (referencePoint g.patch g.angles i))
      (graftPiece g R (Sum.inl j) (referencePoint g.patch g.angles j))≤
        (associatedCount g.patch : ℝ)*(2*legSum g.patch g.angles) := by
  have h := finite_reachable_distance_bound (interiorGraph g.patch)
    (fun i => graftPiece g R (Sum.inl i) (referencePoint g.patch g.angles i))
    (2*legSum g.patch g.angles) (by positivity [legSum_nonneg g.patch g.angles])
    (fun i j h => adjacent_reference_distance_le g R i j h.2) i j
    (actual_interior_reachable g.patch g.angles hx i j)
  simpa only [associatedCount,Nat.card_eq_fintype_card] using h

def decorationLength (p : PatchShape) (x : Coordinates p.shape) (m : PatchRootMark p)
    (hp : 0<associatedCount p) (j : BlackPort p) : ℝ :=
  dist m.2.2.val (referencePoint p x m.1).val+
    (associatedCount p : ℝ)*(2*legSum p x)+
    dist (referencePoint p x (portInterior p hp j)).val (portTrianglePoint p x hp j).val

lemma decorationLength_nonneg (p : PatchShape) (x : Coordinates p.shape) (m : PatchRootMark p)
    (hp : 0<associatedCount p) (j : BlackPort p) : 0≤decorationLength p x m hp j := by
  unfold decorationLength
  positivity [legSum_nonneg p x]

lemma actual_root_to_cutpoint_le_envelope (g : GraftedData) (R : GraftMetricRegularity g)
    (hx : PatchCutRules g.patch g.angles) (hp : 0<associatedCount g.patch) (j : BlackPort g.patch) :
    dist (graftedAreaRoot g R) (graftProjection g R (portChildPoint g j))≤
      decorationLength g.patch g.angles g.mark hp j := by
  rw [←port_midpoints_same_projection g hp j R]
  let i := g.mark.1
  let k := portInterior g.patch hp j
  have h1 := piece_dist_le g R (Sum.inl i) g.mark.2.2 (referencePoint g.patch g.angles i)
  have h2 := all_reference_distance_le g R hx i k
  have h3 := piece_dist_le g R (Sum.inl k) (referencePoint g.patch g.angles k)
    (portTrianglePoint g.patch g.angles hp j)
  have ht1 := dist_triangle (graftedAreaRoot g R)
    (graftPiece g R (Sum.inl i) (referencePoint g.patch g.angles i))
    (graftProjection g R (portPatchPoint g hp j))
  have ht2 := dist_triangle (graftPiece g R (Sum.inl i) (referencePoint g.patch g.angles i))
    (graftPiece g R (Sum.inl k) (referencePoint g.patch g.angles k))
    (graftProjection g R (portPatchPoint g hp j))
  change dist (graftPiece g R (Sum.inl i) g.mark.2.2)
    (graftPiece g R (Sum.inl k) (portTrianglePoint g.patch g.angles hp j))≤_ at ht1
  change dist (graftPiece g R (Sum.inl i) (referencePoint g.patch g.angles i))
    (graftPiece g R (Sum.inl k) (portTrianglePoint g.patch g.angles hp j))≤_ at ht2
  unfold decorationLength
  change _≤dist g.mark.2.2.val (referencePoint g.patch g.angles i).val+
    (associatedCount g.patch : ℝ)*(2*legSum g.patch g.angles)+
    dist (referencePoint g.patch g.angles k).val (portTrianglePoint g.patch g.angles hp j).val
  exact ht1.trans (add_le_add h1 (ht2.trans (add_le_add h2 h3))) |>.trans_eq (by ring)

end WP.V5.Brownian.BC.DecorationPath
