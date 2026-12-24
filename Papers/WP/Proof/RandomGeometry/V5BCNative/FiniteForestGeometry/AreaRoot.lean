import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGeometry.Metric

/-! SAME original unnormalized area and SAME recorded triangle point.
Regularity/isometry are the actual derived chain constructions, not fields. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.FiniteForestGeometry
open Common VertexRoot FiniteAnySidePriorProposal FiniteUniformRootMark
open WP.V5.Brownian.BC.Geometry CyclicReroot

section Diagram
variable (q : MarkedCode) (d : FiniteForestSeed)
  (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
  (r : Vertex (.inl (forgetMark q)) → Fin 3) (gauge : ℝ) (hg : 0<gauge)
  (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
  (hLeaf : ∀ v,IsLeaf (.inl (forgetMark q)) v ↔ forestLeaf d (e v))
  (hPair : ∀ v w j k,Paired (.inl (forgetMark q)) v j w k ↔
    forestPaired d (e v) (turnSide (r v) j) (e w) (turnSide (r w) k))
  (hLambda : ∀ v j,forestLambda d (e v) (turnSide (r v) j)=
    gauge*vertexLambdas (.inl (forgetMark q)) v j)


include gauge hg hq hLeaf hPair hLambda

lemma actualSurface_piece (R : ChainMetricRegularity (.inl (forgetMark q)))
    (v : Vertex (.inl (forgetMark q))) (z : Triangle) :
    actualSurfaceIsometry q d e r gauge hg hq hLeaf hPair hLambda R
      (pieceMap (.inl (forgetMark q)) R v z)=
      graftPiece (finiteGraftedData d) (actualGraftRegularity q d e r gauge hg hq hLeaf hPair hLambda R)
        (e v) (rotationEquiv (r v) z) :=
  actualSurface_projection q d e r gauge hg hq hLeaf hPair hLambda R (v,z)

lemma actualTargetPiece_continuous (R : RegularGluing (.inl (forgetMark q)))
    (v : GraftVertex (finiteGraftedData d)) :
    Continuous (graftPiece (finiteGraftedData d)
      (actualGraftRegularity q d e r gauge hg hq hLeaf hPair hLambda R.metric) v) := by
  let F := actualSurfaceIsometry q d e r gauge hg hq hLeaf hPair hLambda R.metric
  let E : Triangle ≃ᵢ Triangle := {
    rotationEquiv (r (e.symm v)) with isometry_toFun := rotation_isometry _ }
  have he : (F ∘ pieceMap (.inl (forgetMark q)) R.metric (e.symm v)) ∘
      (rotationEquiv (r (e.symm v))).symm =
      graftPiece (finiteGraftedData d)
        (actualGraftRegularity q d e r gauge hg hq hLeaf hPair hLambda R.metric) v := by
    funext z
    change F (pieceMap (.inl (forgetMark q)) R.metric (e.symm v)
      ((rotationEquiv (r (e.symm v))).symm z))=_
    rw [actualSurface_piece q d e r gauge hg hq hLeaf hPair hLambda R.metric,
      (rotationEquiv (r (e.symm v))).apply_symm_apply,e.apply_symm_apply]
  exact he ▸ F.isometry.continuous.comp ((R.pieces_continuous _).comp E.symm.isometry.continuous)

lemma actualSurface_piece_area (R : RegularGluing (.inl (forgetMark q)))
    (v : Vertex (.inl (forgetMark q))) :
    (triangleArea.map (pieceMap (.inl (forgetMark q)) R.metric v)).map
      (actualSurfaceIsometry q d e r gauge hg hq hLeaf hPair hLambda R.metric)=
      triangleArea.map (graftPiece (finiteGraftedData d)
        (actualGraftRegularity q d e r gauge hg hq hLeaf hPair hLambda R.metric) (e v)) := by
  rw [Measure.map_map (actualSurfaceIsometry q d e r gauge hg hq hLeaf hPair hLambda R.metric).isometry.continuous.measurable
    (R.pieces_continuous v).measurable]
  have he : actualSurfaceIsometry q d e r gauge hg hq hLeaf hPair hLambda R.metric ∘
      pieceMap (.inl (forgetMark q)) R.metric v=
      graftPiece (finiteGraftedData d)
        (actualGraftRegularity q d e r gauge hg hq hLeaf hPair hLambda R.metric) (e v) ∘ rotationEquiv (r v) :=
    funext (actualSurface_piece q d e r gauge hg hq hLeaf hPair hLambda R.metric v)
  rw [he]
  have hm := Measure.map_map
    (actualTargetPiece_continuous q d e r gauge hg hq hLeaf hPair hLambda R (e v)).measurable
    (rotation_isometry (r v)).continuous.measurable (μ := triangleArea)
  rw [(rotation_area (r v)).map_eq] at hm
  exact hm.symm

lemma actualSurface_area (R : RegularGluing (.inl (forgetMark q))) :
    (gluedArea (.inl (forgetMark q)) R.metric).map
      (actualSurfaceIsometry q d e r gauge hg hq hLeaf hPair hLambda R.metric)=
      graftedArea (finiteGraftedData d)
        (actualGraftRegularity q d e r gauge hg hq hLeaf hPair hLambda R.metric) := by
  rw [gluedArea,Measure.map_sum
    (actualSurfaceIsometry q d e r gauge hg hq hLeaf hPair hLambda R.metric).isometry.continuous.measurable.aemeasurable]
  simp_rw [actualSurface_piece_area q d e r gauge hg hq hLeaf hPair hLambda R]
  exact Measure.sum_comp_equiv e (fun v => triangleArea.map
    (graftPiece (finiteGraftedData d) (actualGraftRegularity q d e r gauge hg hq hLeaf hPair hLambda R.metric) v))

lemma actualSurface_measurePreserving (R : RegularGluing (.inl (forgetMark q))) :
    MeasurePreserving (actualSurfaceIsometry q d e r gauge hg hq hLeaf hPair hLambda R.metric)
      (gluedArea (.inl (forgetMark q)) R.metric)
      (graftedArea (finiteGraftedData d) (actualGraftRegularity q d e r gauge hg hq hLeaf hPair hLambda R.metric)) :=
  ⟨(actualSurfaceIsometry q d e r gauge hg hq hLeaf hPair hLambda R.metric).isometry.continuous.measurable,
    actualSurface_area q d e r gauge hg hq hLeaf hPair hLambda R⟩

lemma actualSurface_marked_point (R : ChainMetricRegularity (.inl (forgetMark q)))
    (hV : e (finiteMarkedVertex q)=Sum.inl d.2.1.2.1)
    (hPoint : triangleCycle^[(r (finiteMarkedVertex q)).val] q.2.2.2.2=d.2.1.2.2.2) :
    actualSurfaceIsometry q d e r gauge hg hq hLeaf hPair hLambda R
      (pieceMap (.inl (forgetMark q)) R (finiteMarkedVertex q) q.2.2.2.2)=
      graftedAreaRoot (finiteGraftedData d)
        (actualGraftRegularity q d e r gauge hg hq hLeaf hPair hLambda R) := by
  rw [actualSurface_piece q d e r gauge hg hq hLeaf hPair hLambda R,
    hV,rotation_apply,hPoint]
  rfl

end Diagram

/-- Every existing complete finite representation yields an isometry of
these SAME full chain surfaces, preserving unnormalized area and the stored
area point. No new geometric compatibility premise is added. -/
theorem actual_finite_representation_isometry (q : MarkedCode) (d : FiniteForestSeed)
    (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
    (hrep : FiniteMarkedForestRepresents q d) (R : RegularGluing (.inl (forgetMark q))) :
    ∃ G : GraftMetricRegularity (finiteGraftedData d),
    ∃ F : GluedSurface (.inl (forgetMark q)) R.metric ≃ᵢ GraftedSurface (finiteGraftedData d) G,
      MeasurePreserving F (gluedArea (.inl (forgetMark q)) R.metric) (graftedArea (finiteGraftedData d) G) ∧
      F (pieceMap (.inl (forgetMark q)) R.metric (finiteMarkedVertex q) q.2.2.2.2)=
        graftedAreaRoot (finiteGraftedData d) G := by
  rcases hrep with ⟨_,_,e,r,gauge,hg,hLeaf,hPair,hLambda,hV,_,hPoint⟩
  exact ⟨actualGraftRegularity q d e r gauge hg hq hLeaf hPair hLambda R.metric,
    actualSurfaceIsometry q d e r gauge hg hq hLeaf hPair hLambda R.metric,
    actualSurface_measurePreserving q d e r gauge hg hq hLeaf hPair hLambda R,
    actualSurface_marked_point q d e r gauge hg hq hLeaf hPair hLambda R.metric hV hPoint⟩

end WP.V5.Brownian.BC.FiniteForestGeometry
