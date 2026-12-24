import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestOriginLevels.Coordinates

/-! Exact cancellation of the actual global finite origin scale, the
forest lambda gauge, and the selected patch boundary scale. Thus physical
edge-level DIFFERENCES recover the original child root-zero labels/2.
This is not a statement that the origin height of a midpoint equals a level. -/
noncomputable section
namespace WP.V5.Brownian.BC.FiniteForestOriginLevels
open Common VertexRoot FiniteAnySidePriorProposal FiniteUniformRootMark
open FiniteForestGeometry CutMidpointProposal OriginLevelDictionary
open WP.V5.Brownian.BC.Geometry CyclicReroot

section Diagram
variable (q : MarkedCode) (d : FiniteForestSeed)
  (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
  (r : Vertex (.inl (forgetMark q)) → Fin 3) (gauge : ℝ) (hg : 0<gauge)
  (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
  (hLambda : ∀ v k,forestLambda d (e v) (turnSide (r v) k)=
    gauge*vertexLambdas (.inl (forgetMark q)) v k)
  (R : FiniteRealization (forgetMark q))

include hg hq hLambda
lemma actual_child_physical_level (j : BlackPort d.1) (v : RealChildVertex (.inl (d.2.2 j))) :
    physicalSideLevel (forgetMark q) R (originalChildVertex q d e j v)
      (originalChildSide q d e r j v)=
      (letI := R.verticesFinite
       letI := Fintype.ofFinite (Vertex (.inl (forgetMark q)))
       Real.log (finiteOriginScale (forgetMark q)/gauge*
         incomingLambda (patchCode (finiteGraftedData d)) (blackStub (finiteGraftedData d) j)/Real.sqrt 2))+
       incomingLabel (.inl (d.2.2 j)) v.val/2 := by
  let _ := R.verticesFinite
  let _ := Fintype.ofFinite (Vertex (.inl (forgetMark q)))
  have hs : finiteOriginScale (forgetMark q)≠0 :=
    ne_of_gt (actual_finiteOriginScale_positive ⟨forgetMark q,hq⟩)
  have hb : incomingLambda (patchCode (finiteGraftedData d)) (blackStub (finiteGraftedData d) j)≠0 :=
    Real.exp_ne_zero _
  have h2 : Real.sqrt 2≠0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  change Real.log (finiteOriginScale (forgetMark q)*
    vertexLambdas (.inl (forgetMark q)) (originalChildVertex q d e j v)
      (originalChildSide q d e r j v)/Real.sqrt 2)=_
  rw [actual_original_child_lambda q d e r gauge hg hLambda j v]
  have he : finiteOriginScale (forgetMark q)*
      (incomingLambda (patchCode (finiteGraftedData d)) (blackStub (finiteGraftedData d) j)*
        incomingLambda (.inl (d.2.2 j)) v.val/gauge)/Real.sqrt 2=
      (finiteOriginScale (forgetMark q)/gauge*
        incomingLambda (patchCode (finiteGraftedData d)) (blackStub (finiteGraftedData d) j)/Real.sqrt 2)*
        Real.exp (incomingLabel (.inl (d.2.2 j)) v.val/2) := by
    unfold incomingLambda
    ring
  rw [he,Real.log_mul (div_ne_zero (mul_ne_zero (div_ne_zero hs (ne_of_gt hg)) hb) h2)
    (Real.exp_ne_zero _),Real.log_exp]

lemma actual_child_physical_gap (j : BlackPort d.1) (v : RealChildVertex (.inl (d.2.2 j))) :
    physicalSideLevel (forgetMark q) R (originalChildVertex q d e j v)
      (originalChildSide q d e r j v)-
    physicalSideLevel (forgetMark q) R
      (originalChildVertex q d e j (firstChildVertex (finiteGraftedData d) j))
      (originalChildSide q d e r j (firstChildVertex (finiteGraftedData d) j))=
      incomingLabel (.inl (d.2.2 j)) v.val/2 := by
  rw [actual_child_physical_level q d e r gauge hg hq hLambda R j v,
    actual_child_physical_level q d e r gauge hg hq hLambda R j (firstChildVertex (finiteGraftedData d) j),
    actual_first_child_label]
  ring
end Diagram

/-- SAME existing representation witnesses; the common scale cancels for
EVERY child and EVERY actual real child vertex, including a nil child. -/
theorem actual_finite_representation_child_levels (q : MarkedCode) (d : FiniteForestSeed)
    (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
    (hrep : FiniteMarkedForestRepresents q d) (R : FiniteRealization (forgetMark q)) :
    ∃ (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
      (r : Vertex (.inl (forgetMark q)) → Fin 3) (gauge : ℝ),
      0<gauge ∧
      (∀ v k,forestLambda d (e v) (turnSide (r v) k)=
        gauge*vertexLambdas (.inl (forgetMark q)) v k) ∧
      ∀ (j : BlackPort d.1) (v : RealChildVertex (.inl (d.2.2 j))),
        physicalSideLevel (forgetMark q) R (originalChildVertex q d e j v)
          (originalChildSide q d e r j v)-
        physicalSideLevel (forgetMark q) R
          (originalChildVertex q d e j (firstChildVertex (finiteGraftedData d) j))
          (originalChildSide q d e r j (firstChildVertex (finiteGraftedData d) j))=
          incomingLabel (.inl (d.2.2 j)) v.val/2 := by
  rcases hrep with ⟨_,_,e,r,gauge,hg,_,_,hLambda,_,_,_⟩
  exact ⟨e,r,gauge,hg,hLambda,actual_child_physical_gap q d e r gauge hg hq hLambda R⟩

end WP.V5.Brownian.BC.FiniteForestOriginLevels
