import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.TriangleLeg
import Papers.WP.Proof.RandomGeometry.V5BCNative.CompletionOriginBarrier.PatchDistance
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootCutGeometry.Distance
import Mathlib.Topology.Path

/-! The actual finite patch route on both original hyperbolic surfaces. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace WP.V5.Brownian.BC.DecorationPath

open Common VertexRoot P0RootProposal RootForestAddresses RootForestGeometry
open RootCutGeometry CompletionOriginBarrier FiniteChainCompletion CyclicReroot RootForestEdges
open WP.V5.Brownian.BC.Geometry
open Set MeasureTheory WP.V5.Spectral.PlanarCutoffs
open scoped unitInterval UpperHalfPlane

open Classical in
/-- Evaluation of one chosen original route leg in its original triangle
coordinates. At the final point of a seam use the next triangle's
representative of the same physical point. -/
def decorationChartLeg (p : PatchShape) (v w : PatchPoint p) (t : unitInterval) : PatchPoint p :=
  if v.1 = w.1 then (v.1,borelTriangleRouteLeg v.2 w.2 t)
  else if t = 1 then w else v

set_option maxHeartbeats 350000 in
theorem measurable_decorationChartLeg (p : PatchShape) :
    Measurable (fun q : (PatchPoint p × PatchPoint p) × unitInterval =>
      decorationChartLeg p q.1.1 q.1.2 q.2) := by
  classical
  let X := (PatchPoint p × PatchPoint p) × unitInterval
  let firstPoint (q : X) : PatchPoint p := q.1.1
  let secondPoint (q : X) : PatchPoint p := q.1.2
  let tm (q : X) : unitInterval := q.2
  have hFrom : Measurable firstPoint := measurable_fst.fst
  have hTo : Measurable secondPoint := measurable_fst.snd
  have ht : Measurable tm := measurable_snd
  let ends (q : X) : (Triangle × Triangle) × unitInterval :=
    (((firstPoint q).2,(secondPoint q).2),tm q)
  have hEnds : Measurable ends := (hFrom.snd.prodMk hTo.snd).prodMk ht
  have hLeg := measurable_borelTriangleRouteLeg.comp hEnds
  have hSame : MeasurableSet {q : X | (firstPoint q).1 = (secondPoint q).1} :=
    measurableSet_eq_fun hFrom.fst hTo.fst
  have hLast : MeasurableSet {q : X | tm q = 1} :=
    measurableSet_eq_fun ht measurable_const
  have hSeam : Measurable (fun q : X => if tm q = 1 then secondPoint q else firstPoint q) :=
    Measurable.ite hLast hTo hFrom
  have hAll : Measurable (fun q : X => if (firstPoint q).1 = (secondPoint q).1 then
      ((firstPoint q).1,borelTriangleRouteLeg (firstPoint q).2 (secondPoint q).2 (tm q))
      else if tm q = 1 then secondPoint q else firstPoint q) :=
    Measurable.ite hSame (hFrom.fst.prodMk hLeg) hSeam
  convert hAll using 1
  funext q
  by_cases h : q.1.1.1 = q.1.2.1 <;> by_cases he : q.2 = (1:unitInterval) <;>
    simp [decorationChartLeg,firstPoint,secondPoint,tm,h,he]

set_option maxHeartbeats 350000 in
theorem actual_decoration_route_borel_chart_legs
    (p : PatchShape) (i : InteriorIndex p) (a : Fin (interiorDegree p i))
    (j : BlackPort p) (hp : 0 < associatedCount p)
    (hr : (interiorGraph p).Reachable i (portInterior p hp j)) :
    ∃ (n : ℕ) (Q : (Coordinates p.shape × Triangle) → Fin (n+1) → PatchPoint p),
      Measurable Q ∧
      (∀ k : Fin n, Measurable (fun q : (Coordinates p.shape × Triangle) × unitInterval =>
        decorationChartLeg p (Q q.1 k.castSucc) (Q q.1 k.succ) q.2)) ∧
      ∀ x z,
        Q (x,z) 0 = (i,z) ∧
        Q (x,z) (Fin.last n) = (portInterior p hp j,portTrianglePoint p x hp j) ∧
        (∀ k : Fin n, PatchMidpointStep p x (Q (x,z) k.castSucc) (Q (x,z) k.succ)) ∧
        patchLength p n (Q (x,z)) = decorationRouteLength ⟨p,(x,⟨i,(a,z)⟩,j)⟩ := by
  obtain ⟨n,Q,hQ,hShape⟩ := actual_decoration_route_borel_coordinates p i a j hp hr
  refine ⟨n,Q,hQ,?_,?_⟩
  · intro k
    exact (measurable_decorationChartLeg p).comp
      ((((measurable_pi_apply k.castSucc).comp hQ).comp measurable_fst).prodMk
        (((measurable_pi_apply k.succ).comp hQ).comp measurable_fst) |>.prodMk measurable_snd)
  · intro x z
    obtain ⟨h₀,h₁,_,hStep,hLen⟩ := hShape x z
    exact ⟨h₀,h₁,hStep,hLen⟩

set_option maxHeartbeats 350000 in
private theorem actual_patchStep_path {X : Type*} [MetricSpace X]
    (p : PatchShape) (x : Coordinates p.shape) (φ : PatchPoint p → X)
    (hLip : ∀ i : InteriorIndex p, LipschitzWith 1 (fun z : Triangle => φ (i,z)))
    (hSeam : ∀ (i j : InteriorIndex p) (a b : Fin 3),
      WP.V5.Brownian.BC.CyclicReroot.indexedPaired p.shape (interiorEmbedding p i) a
        (interiorEmbedding p j) b →
      φ (i,sideMidpoint p x i a) = φ (j,sideMidpoint p x j b))
    (v w : PatchPoint p) (hvw : PatchMidpointStep p x v w) :
    ∃ γ : Path (φ v) (φ w), range γ ⊆ range φ ∧
      ∀ s t : unitInterval, dist (γ s) (γ t) ≤ dist s t * patchCharge p v w := by
  classical
  obtain ⟨i,v⟩ := v
  obtain ⟨j,w⟩ := w
  let f (t : unitInterval) := φ (decorationChartLeg p (i,v) (j,w) t)
  have h₀ : f 0 = φ (i,v) := by
    by_cases hij : i = j <;> simp [f,decorationChartLeg,hij,borelTriangleRouteLeg_zero]
  have h₁ : f 1 = φ (j,w) := by
    by_cases hij : i = j <;> simp [f,decorationChartLeg,hij,borelTriangleRouteLeg_one]
  have hBound (s t : unitInterval) :
      dist (f s) (f t) ≤ dist s t * patchCharge p (i,v) (j,w) := by
    by_cases hij : i = j
    · subst j
      let a := borelTriangleRouteLeg v w
      let α := borelHyperbolicSegment v.val w.val
      have hF (u : unitInterval) : f u = φ (i,a u) := by
        simp [f,decorationChartLeg,a]
      have hDist := (borelHyperbolicSegment_spec v.val w.val).2.2.2.1
      rw [hF s,hF t]
      calc
        _ ≤ dist (a s) (a t) := by
          simpa only [NNReal.coe_one,one_mul] using (hLip i).dist_le_mul (a s) (a t)
        _ = _ := by
          change dist (α s) (α t) = dist (s:ℝ) (t:ℝ) * patchCharge p (i,v) (i,w)
          rw [hDist,Real.dist_eq]
          simp only [patchCharge,↓reduceIte]
    · obtain ⟨a,b,hPair,hv,hw⟩ := hvw.resolve_left hij
      change v = sideMidpoint p x i a at hv
      change w = sideMidpoint p x j b at hw
      have hSame : φ (i,v) = φ (j,w) := by
        rw [hv,hw]
        exact hSeam i j a b hPair
      have hF (u : unitInterval) : f u = φ (i,v) := by
        by_cases hu : u = 1 <;> simp [f,decorationChartLeg,hij,hu,←hSame]
      rw [hF s,hF t,dist_self]
      simp [patchCharge,hij]
  have hNonneg : 0 ≤ patchCharge p (i,v) (j,w) := by
    unfold patchCharge
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  have hLipF : LipschitzWith (Real.toNNReal (patchCharge p (i,v) (j,w))) f :=
    LipschitzWith.of_dist_le_mul fun s t => by
      rw [Real.coe_toNNReal _ hNonneg,mul_comm]
      exact hBound s t
  let γ : Path (φ (i,v)) (φ (j,w)) := ⟨⟨f,hLipF.continuous⟩,h₀,h₁⟩
  refine ⟨γ,?_,fun s t => hBound s t⟩
  rintro _ ⟨t,rfl⟩
  exact ⟨decorationChartLeg p (i,v) (j,w) t,rfl⟩

private theorem actual_graft_patchStep_path (g : GraftedData) (R : GraftMetricRegularity g)
    (v w : PatchPoint g.patch) (hvw : PatchMidpointStep g.patch g.angles v w) :
    let φ (x : PatchPoint g.patch) := graftPiece g R (Sum.inl x.1) x.2
    ∃ γ : Path (φ v) (φ w), range γ ⊆ range φ ∧
      ∀ s t : unitInterval, dist (γ s) (γ t) ≤ dist s t * patchCharge g.patch v w := by
  intro φ
  exact actual_patchStep_path g.patch g.angles φ
    (fun i => DecorationPath.piece_lipschitz g R (Sum.inl i))
    (fun i j a b h => actual_midpoints_identified g R i j a b h) v w hvw

/-- One actual marked patch gives the same finite collection of route
legs and the same length bound in every completion of its children. -/
theorem actual_all_completions_share_decoration_route
    (p : PatchShape) (x : Coordinates p.shape) (m : PatchRootMark p)
    (hx : PatchCutRules p x) (j : BlackPort p) :
    let hp := mark_associatedCount_pos p m
    ∃ (n : ℕ) (q : Fin (n+1) → PatchPoint p),
      q 0 = (m.1,m.2.2) ∧ q ⟨n,by omega⟩ = (portInterior p hp j,portTrianglePoint p x hp j) ∧
      patchLength p n q = decorationRouteLength ⟨p,(x,m,j)⟩ ∧
      patchLength p n q ≤ cutLength ⟨p,(x,m,j)⟩ ∧
      ∀ (c : BlackPort p → Code) (R : GraftMetricRegularity ⟨p,x,m,c⟩),
        let φ (z : PatchPoint p) := graftPiece ⟨p,x,m,c⟩ R (Sum.inl z.1) z.2
        ∀ k : Fin n, ∃ γ : Path (φ (q k.castSucc)) (φ (q k.succ)),
          range γ ⊆ range φ ∧ ∀ s t : unitInterval,
            dist (γ s) (γ t) ≤ dist s t * patchCharge p (q k.castSucc) (q k.succ) := by
  intro hp
  obtain ⟨n,q,_,hStart,hEnd,hSteps,hExact,hCost⟩ :=
    actual_finite_decoration_chain_exact_length p x m hx j
  exact ⟨n,q,hStart,hEnd,hExact,hCost,fun c R k => actual_graft_patchStep_path ⟨p,x,m,c⟩ R _ _ (hSteps k)⟩

/-- The same constructed original triangle chain lifts to genuine
paths on both the original infinite source and every sufficiently deep
literal finite completion. Every leg stays in the common marked
decoration and the sum of its speed bounds is at most `cutLength`. -/
theorem actual_original_decoration_route
    (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (j : BlackPort d.1) (h : ℕ) (hH : observationDepth w d hd ≤ h)
    (RInf : ChainMetricRegularity (.inr w))
    (Rf : ChainMetricRegularity (.inl (completion w h))) :
    let φInf (z : PatchPoint d.1) := pieceMap (.inr w) RInf (sourcePatchVertex w d hd z.1) z.2
    let φf (z : PatchPoint d.1) :=
      pieceMap (.inl (completion w h)) Rf (finitePatchVertex w d hd h hH z.1) z.2
    let hp := mark_associatedCount_pos d.1 m
    ∃ (n : ℕ) (q : Fin (n+1) → PatchPoint d.1),
      q 0 = (m.1,m.2.2) ∧ q ⟨n,by omega⟩ = (portInterior d.1 hp j,portTrianglePoint d.1 d.2.1 hp j) ∧
      φInf (q 0) = sourceRecordedPoint w d hd m RInf ∧
      φInf (q ⟨n,by omega⟩) = sourcePortPoint w d hd j RInf ∧
      φf (q ⟨n,by omega⟩) =
        pieceMap (.inl (completion w h)) Rf (finitePortVertex w d hd h hH j)
          (triangleSide 0 (vertexCentre (.inl (completion w h)) (finitePortVertex w d hd h hH j) 0)) ∧
      patchLength d.1 n q = decorationRouteLength ⟨d.1,(d.2.1,m,j)⟩ ∧
      patchLength d.1 n q ≤ cutLength ⟨d.1,(d.2.1,m,j)⟩ ∧
      (∀ k : Fin n, ∃ γ : Path (φInf (q k.castSucc)) (φInf (q k.succ)),
        range γ ⊆ range φInf ∧ ∀ s t : unitInterval,
          dist (γ s) (γ t) ≤ dist s t * patchCharge d.1 (q k.castSucc) (q k.succ)) ∧
      (∀ k : Fin n, ∃ γ : Path (φf (q k.castSucc)) (φf (q k.succ)),
        range γ ⊆ range φf ∧ ∀ s t : unitInterval,
          dist (γ s) (γ t) ≤ dist s t * patchCharge d.1 (q k.castSucc) (q k.succ)) := by
  intro φInf φf hp
  obtain ⟨n,q,_,hStart,hEnd,hStep,hExact,hCost⟩ :=
    actual_finite_decoration_chain_exact_length d.1 d.2.1 m hd.2.1.2.2 j
  obtain ⟨e,hAddr,hLeaf,hPair,hCentre,_⟩ := actual_complete_root_diagram w d hd m
  let g := rootGraftedData d m
  let G := actualGraftRegularity (.inr w) g e hLeaf hPair hCentre RInf
  let F := actualSurfaceIsometry (.inr w) g e hLeaf hPair hCentre RInf
  have hPatch (i : InteriorIndex d.1) : e (sourcePatchVertex w d hd i) = Sum.inl i := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    apply Subtype.ext
    exact (sourcePatchVertex_address w d hd i).trans
      (actual_source_patch_address w d m e hAddr i).symm
  have hPort : e (sourcePortVertex w d hd j) = Sum.inr ⟨j,firstChildVertex g j⟩ := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    apply Subtype.ext
    exact (sourcePortVertex_address w d hd j).trans
      (actual_source_first_address w d hd m e hAddr j).symm
  have hPortInf : φInf (q ⟨n,by omega⟩) = sourcePortPoint w d hd j RInf := by
    rw [hEnd]
    apply F.injective
    change F (pieceMap (.inr w) RInf (sourcePatchVertex w d hd _) _) =
      F (pieceMap (.inr w) RInf (sourcePortVertex w d hd j) _)
    rw [actualSurface_piece,actualSurface_piece,hPatch,hPort,
      ←hCentre (sourcePortVertex w d hd j) 0,hPort]
    exact port_midpoints_same_projection g hp j G
  have hPortf : φf (q ⟨n,by omega⟩) =
      pieceMap (.inl (completion w h)) Rf (finitePortVertex w d hd h hH j)
        (triangleSide 0 (vertexCentre (.inl (completion w h)) (finitePortVertex w d hd h hH j) 0)) := by
    rw [hEnd]
    have hx := original_midpoints_identified (.inl (completion w h)) Rf _ _
      (portSide d.1 j) 0 (finitePortVertex_cut w d hd m h hH j).1
    rw [(finitePatchVertex_data w d hd h hH (portInterior d.1 hp j)).2.2] at hx
    exact hx
  refine ⟨n,q,hStart,hEnd,?_,hPortInf,hPortf,hExact,hCost,?_,?_⟩
  · rw [hStart]
    rfl
  · intro k
    apply actual_patchStep_path d.1 d.2.1 φInf _ _ _ _ (hStep k)
    · intro i
      exact CompletionOriginBarrier.piece_lipschitz (.inr w) RInf (sourcePatchVertex w d hd i)
    · intro i l a b hl
      apply F.injective
      change F (pieceMap (.inr w) RInf (sourcePatchVertex w d hd i) _) =
        F (pieceMap (.inr w) RInf (sourcePatchVertex w d hd l) _)
      rw [actualSurface_piece,actualSurface_piece,hPatch,hPatch]
      exact actual_midpoints_identified g G i l a b hl
  · intro k
    apply actual_patchStep_path d.1 d.2.1 φf _ _ _ _ (hStep k)
    · intro i
      exact CompletionOriginBarrier.piece_lipschitz (.inl (completion w h)) Rf
        (finitePatchVertex w d hd h hH i)
    · exact finite_patch_midpoints_identified w d hd h hH Rf

end WP.V5.Brownian.BC.DecorationPath
