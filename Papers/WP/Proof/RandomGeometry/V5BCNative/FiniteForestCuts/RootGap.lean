import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGeometry.AreaRoot
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestCuts.Midpoint
import Papers.WP.Proof.RandomGeometry.V5BCNative.Classical.FiniteOriginCactus
import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.RectifiableRoute

/-! The SAME original finite marked point and selected entry cut. The
physical root/unit-cusp offset cancels only in DIFFERENCES, for epsilon0/1. -/
noncomputable section
open Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.FiniteForestCuts
open Common VertexRoot FiniteAnySidePriorProposal FiniteUniformRootMark
open FiniteForestGeometry FiniteForestOriginLevels CutMidpointProposal OriginCactusProposal DecorationPath
open WP.V5.Brownian.BC.Geometry CyclicReroot

def markedPoint (q : MarkedCode) (R : FiniteRealization (forgetMark q)) :
    GluedSurface (.inl (forgetMark q)) R.geometry.regular.metric :=
  pieceMap (.inl (forgetMark q)) R.geometry.regular.metric (finiteMarkedVertex q) q.2.2.2.2

def entryPoint (q : MarkedCode) (d : FiniteForestSeed)
    (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
    (r : Vertex (.inl (forgetMark q)) → Fin 3) (R : FiniteRealization (forgetMark q))
    (p : BlackPort d.1) : GluedSurface (.inl (forgetMark q)) R.geometry.regular.metric :=
  pieceMap (.inl (forgetMark q)) R.geometry.regular.metric
    (originalChildVertex q d e p (firstChildVertex (finiteGraftedData d) p))
    (triangleSide (originalChildSide q d e r p (firstChildVertex (finiteGraftedData d) p))
      (vertexCentre (.inl (forgetMark q))
        (originalChildVertex q d e p (firstChildVertex (finiteGraftedData d) p))
        (originalChildSide q d e r p (firstChildVertex (finiteGraftedData d) p))))

section Diagram
variable (q : MarkedCode) (d : FiniteForestSeed)
  (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
  (r : Vertex (.inl (forgetMark q)) → Fin 3) (s : ℝ) (hs : 0<s)
  (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
  (hLeaf : ∀ v,IsLeaf (.inl (forgetMark q)) v ↔ forestLeaf d (e v))
  (hPair : ∀ v w j k,Paired (.inl (forgetMark q)) v j w k ↔
    forestPaired d (e v) (turnSide (r v) j) (e w) (turnSide (r w) k))
  (hL : ∀ v j,forestLambda d (e v) (turnSide (r v) j)=s*vertexLambdas (.inl (forgetMark q)) v j)
  (R : FiniteRealization (forgetMark q))

lemma actual_entryPoint_image (p : BlackPort d.1) :
    actualSurfaceIsometry q d e r s hs hq hLeaf hPair hL R.geometry.regular.metric
      (entryPoint q d e r R p)=
      graftProjection (finiteGraftedData d)
        (actualGraftRegularity q d e r s hs hq hLeaf hPair hL R.geometry.regular.metric)
        (portChildPoint (finiteGraftedData d) p) := by
  let v := originalChildVertex q d e p (firstChildVertex (finiteGraftedData d) p)
  let j := originalChildSide q d e r p (firstChildVertex (finiteGraftedData d) p)
  have hE : e v=Sum.inr ⟨p,firstChildVertex (finiteGraftedData d) p⟩ := e.apply_symm_apply _
  have hJ : turnSide (r v) j=0 := actual_child_side_rotation q d e r p _
  have hC := diagram_centres q d e r s hs hq hL v j
  rw [hE,hJ] at hC
  change vertexCentre (.inl (d.2.2 p)) (firstChildVertex (finiteGraftedData d) p).val 0=
    vertexCentre (.inl (forgetMark q)) v j at hC
  unfold entryPoint
  rw [actualSurface_piece,rotation_side,hE,hJ,←hC]
  rfl

include s hs hq hLeaf hPair hL
lemma actual_marked_to_entry_distance_at_route_length (hd : BlobPatchCell d.1 d.2.1.1)
    (hV : e (finiteMarkedVertex q)=Sum.inl d.2.1.2.1)
    (hPoint : triangleCycle^[(r (finiteMarkedVertex q)).val] q.2.2.2.2=d.2.1.2.2.2)
    (p : BlackPort d.1) :
    dist (markedPoint q R) (entryPoint q d e r R p)≤decorationRouteLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩ := by
  let F := actualSurfaceIsometry q d e r s hs hq hLeaf hPair hL R.geometry.regular.metric
  have hroot : F (markedPoint q R)=graftedAreaRoot (finiteGraftedData d)
      (actualGraftRegularity q d e r s hs hq hLeaf hPair hL R.geometry.regular.metric) :=
    actualSurface_marked_point q d e r s hs hq hLeaf hPair hL R.geometry.regular.metric hV hPoint
  obtain ⟨γ,_,_,hVar⟩ := actual_completed_decoration_rectifiable_path (finiteGraftedData d)
    (actualGraftRegularity q d e r s hs hq hLeaf hPair hL R.geometry.regular.metric) hd p
  have hDist := (eVariationOn.edist_le γ.extend (s := Icc (0:ℝ) 1)
    (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)).trans hVar
  rw [γ.extend_zero,γ.extend_one,edist_dist] at hDist
  have hNonneg := (actual_decorationRouteLength_bounds d.1 d.2.1.1 d.2.1.2 hd.2.2 p).1
  calc
    _ = dist (F (markedPoint q R)) (F (entryPoint q d e r R p)) := (F.isometry.dist_eq _ _).symm
    _ = _ := by rw [hroot,actual_entryPoint_image]
    _ ≤ _ := (ENNReal.ofReal_le_ofReal_iff hNonneg).mp hDist

lemma actual_marked_to_entry_distance (hd : BlobPatchCell d.1 d.2.1.1)
    (hV : e (finiteMarkedVertex q)=Sum.inl d.2.1.2.1)
    (hPoint : triangleCycle^[(r (finiteMarkedVertex q)).val] q.2.2.2.2=d.2.1.2.2.2)
    (p : BlackPort d.1) :
    dist (markedPoint q R) (entryPoint q d e r R p)≤cutLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩ := by
  exact (actual_marked_to_entry_distance_at_route_length q d e r s hs hq hLeaf hPair hL R hd hV hPoint p).trans
    (actual_decorationRouteLength_bounds d.1 d.2.1.1 d.2.1.2 hd.2.2 p).2

lemma actual_root_height_gap_at_route_length (hd : BlobPatchCell d.1 d.2.1.1)
    (hc : ∀ p : BlackPort d.1,StrictAdmissible (Real.pi/2) (d.2.2 p).1 (d.2.2 p).2)
    (hV : e (finiteMarkedVertex q)=Sum.inl d.2.1.2.1)
    (hPoint : triangleCycle^[(r (finiteMarkedVertex q)).val] q.2.2.2.2=d.2.1.2.2.2)
    (p : BlackPort d.1) (v : RealChildVertex (.inl (d.2.2 p))) :
    -decorationRouteLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩-incomingLabel (.inl (d.2.2 p)) v.val/2≤
      finiteSignedOriginDistance (forgetMark q) R (markedPoint q R)-
        physicalSideLevel (forgetMark q) R (originalChildVertex q d e p v) (originalChildSide q d e r p v) := by
  obtain ⟨b,k,hcut⟩ := actual_original_child_entry_cut q d e r s hs hLeaf hPair hL hd hc p
  have hgap := ReviewedGeometry.actual_child_levels_relative_to_cut q d e r s hs hq hL R p b k hcut v
  have hdist := actual_marked_to_entry_distance_at_route_length q d e r s hs hq hLeaf hPair hL R hd hV hPoint p
  have hLip := (Classical.published_finite_origin_cactus ⟨forgetMark q,hq⟩ R).1
  have hh := hLip.dist_le_mul (markedPoint q R) (entryPoint q d e r R p)
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hh
  change physicalSideLevel (forgetMark q) R (originalChildVertex q d e p v)
    (originalChildSide q d e r p v)-finiteSignedOriginDistance (forgetMark q) R (entryPoint q d e r R p)=
      incomingLabel (.inl (d.2.2 p)) v.val/2 at hgap
  have hn := neg_abs_le (finiteSignedOriginDistance (forgetMark q) R (markedPoint q R)-
    finiteSignedOriginDistance (forgetMark q) R (entryPoint q d e r R p))
  linarith

lemma actual_root_height_gap (hd : BlobPatchCell d.1 d.2.1.1)
    (hc : ∀ p : BlackPort d.1,StrictAdmissible (Real.pi/2) (d.2.2 p).1 (d.2.2 p).2)
    (hV : e (finiteMarkedVertex q)=Sum.inl d.2.1.2.1)
    (hPoint : triangleCycle^[(r (finiteMarkedVertex q)).val] q.2.2.2.2=d.2.1.2.2.2)
    (p : BlackPort d.1) (v : RealChildVertex (.inl (d.2.2 p))) :
    -cutLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩-incomingLabel (.inl (d.2.2 p)) v.val/2≤
      finiteSignedOriginDistance (forgetMark q) R (markedPoint q R)-
        physicalSideLevel (forgetMark q) R (originalChildVertex q d e p v) (originalChildSide q d e r p v) := by
  have hGap := actual_root_height_gap_at_route_length q d e r s hs hq hLeaf hPair hL R hd hc hV hPoint p v
  have hLength := (actual_decorationRouteLength_bounds d.1 d.2.1.1 d.2.1.2 hd.2.2 p).2
  linarith only [hGap,hLength]

end Diagram

/-- Full original finite root recipe: actual root-height versus EVERY child
edge has the paper's exact -ell_dec-L/2 lower bound. No offset0, source/q law,
separation, cactus conclusion or extra metric premise is supplied. -/
theorem actual_finite_representation_root_height_gap (q : MarkedCode) (d : FiniteForestSeed)
    (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
    (hrep : FiniteMarkedForestRepresents q d)
    (hc : ∀ p : BlackPort d.1,StrictAdmissible (Real.pi/2) (d.2.2 p).1 (d.2.2 p).2)
    (R : FiniteRealization (forgetMark q)) :
    ∃ (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
      (r : Vertex (.inl (forgetMark q)) → Fin 3),
      ∀ (p : BlackPort d.1) (v : RealChildVertex (.inl (d.2.2 p))),
        -cutLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩-incomingLabel (.inl (d.2.2 p)) v.val/2≤
          finiteSignedOriginDistance (forgetMark q) R (markedPoint q R)-
            physicalSideLevel (forgetMark q) R (originalChildVertex q d e p v) (originalChildSide q d e r p v) := by
  obtain ⟨hd,hn,e,r,s,hs,hLeaf,hPair,hL,hV,hPort,hPoint⟩ := hrep
  exact ⟨e,r,actual_root_height_gap q d e r s hs hq hLeaf hPair hL R hd hc hV hPoint⟩

/-- Original finite marked WP representative with the exact Borel route
length used in the infinite side of the Y.3 proof. -/
theorem actual_finite_representation_root_height_gap_at_route_length (q : MarkedCode) (d : FiniteForestSeed)
    (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
    (hrep : FiniteMarkedForestRepresents q d)
    (hc : ∀ p : BlackPort d.1,StrictAdmissible (Real.pi/2) (d.2.2 p).1 (d.2.2 p).2)
    (R : FiniteRealization (forgetMark q)) :
    ∃ (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
      (r : Vertex (.inl (forgetMark q)) → Fin 3),
      ∀ (p : BlackPort d.1) (v : RealChildVertex (.inl (d.2.2 p))),
        -decorationRouteLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩-incomingLabel (.inl (d.2.2 p)) v.val/2≤
          finiteSignedOriginDistance (forgetMark q) R (markedPoint q R)-
            physicalSideLevel (forgetMark q) R (originalChildVertex q d e p v) (originalChildSide q d e r p v) := by
  obtain ⟨hd,hn,e,r,s,hs,hLeaf,hPair,hL,hV,hPort,hPoint⟩ := hrep
  exact ⟨e,r,actual_root_height_gap_at_route_length q d e r s hs hq hLeaf hPair hL R hd hc hV hPoint⟩

end WP.V5.Brownian.BC.FiniteForestCuts
