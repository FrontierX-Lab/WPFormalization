import Papers.WP.Proof.RandomGeometry.V5BCNative.Classical.FiniteCutMidpoint
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestOriginLevels.Levels

/-! Genuine physical-level cancellation at the SAME actual selected cut
point. Only this BASE edge must be cut; descendant sides may be uncut.
This does NOT set the original root/unit-origin gauge offset to zero. -/
noncomputable section
namespace WP.V5.Brownian.BC.ReviewedGeometry
open Common VertexRoot FiniteAnySidePriorProposal FiniteUniformRootMark
open FiniteForestGeometry FiniteForestOriginLevels CutMidpointProposal OriginCactusProposal
open WP.V5.Brownian.BC.Geometry CyclicReroot

theorem actual_child_levels_relative_to_cut (q : MarkedCode) (d : FiniteForestSeed)
    (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
    (r : Vertex (.inl (forgetMark q)) → Fin 3) (gauge : ℝ) (hg : 0<gauge)
    (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
    (hLambda : ∀ v k,forestLambda d (e v) (turnSide (r v) k)=
      gauge*vertexLambdas (.inl (forgetMark q)) v k)
    (R : FiniteRealization (forgetMark q)) (j : BlackPort d.1)
    (b : Vertex (.inl (forgetMark q))) (k : Fin 3)
    (hcut : CutPair (.inl (forgetMark q))
      (originalChildVertex q d e j (firstChildVertex (finiteGraftedData d) j))
      (originalChildSide q d e r j (firstChildVertex (finiteGraftedData d) j)) b k)
    (v : RealChildVertex (.inl (d.2.2 j))) :
    physicalSideLevel (forgetMark q) R (originalChildVertex q d e j v)
      (originalChildSide q d e r j v)-
      finiteSignedOriginDistance (forgetMark q) R
        (pieceMap (.inl (forgetMark q)) R.geometry.regular.metric
          (originalChildVertex q d e j (firstChildVertex (finiteGraftedData d) j))
          (triangleSide (originalChildSide q d e r j (firstChildVertex (finiteGraftedData d) j))
            (vertexCentre (.inl (forgetMark q))
              (originalChildVertex q d e j (firstChildVertex (finiteGraftedData d) j))
              (originalChildSide q d e r j (firstChildVertex (finiteGraftedData d) j)))))=
        incomingLabel (.inl (d.2.2 j)) v.val/2 := by
  rw [Classical.published_finite_cut_midpoint ⟨forgetMark q,hq⟩ R _ _ _ _ hcut]
  exact actual_child_physical_gap q d e r gauge hg hq hLambda R j v

end WP.V5.Brownian.BC.ReviewedGeometry
