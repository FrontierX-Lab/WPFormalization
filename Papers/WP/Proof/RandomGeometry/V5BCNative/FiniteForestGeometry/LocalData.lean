import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGeometry.Incidence
import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.Centres

/-! Exact local metric data from the EXISTING full finite forest diagram.
No metric, area, isometry, probability or limit is an assumed diagram field. -/
noncomputable section
namespace WP.V5.Brownian.BC.FiniteForestGeometry
open Common VertexRoot FiniteAnySidePriorProposal FiniteUniformRootMark
open WP.V5.Brownian.BC.Geometry CyclicReroot

def forestCentre (d : FiniteForestSeed) : GraftVertex (finiteGraftedData d) → Fin 3 → ℝ :=
  Sum.elim (fun i => vertexCentre (patchCode (finiteGraftedData d)) (patchVertex (finiteGraftedData d) i))
    (fun v => vertexCentre (.inl (d.2.2 v.1)) v.2.val)

lemma vertexCentre_logRatio (c : Code) (v : Vertex c)
    (hL : ∀ k,vertexLambdas c v k≠0) (j : Fin 3) :
    vertexCentre c v j=Real.log (vertexLambdas c v (j+1))-Real.log (vertexLambdas c v (j+2)) := by
  cases he : vertexAngles c v with
  | none => simp [vertexCentre,he,vertexLambdas]
  | some ab =>
    simpa only [vertexCentre,he] using DecorationPath.sideCentre_logRatio_nonzero (vertexLambdas c v) hL j

lemma forestCentre_logRatio (d : FiniteForestSeed) (v : GraftVertex (finiteGraftedData d))
    (hL : ∀ k,forestLambda d v k≠0) (j : Fin 3) :
    forestCentre d v j=Real.log (forestLambda d v (j+1))-Real.log (forestLambda d v (j+2)) := by
  cases v with
  | inl i => exact vertexCentre_logRatio _ _ hL j
  | inr v =>
    have hn (k : Fin 3) : vertexLambdas (.inl (d.2.2 v.1)) v.2.val k≠0 := by
      have hh := hL k
      change incomingLambda _ _*vertexLambdas _ _ k≠0 at hh
      exact right_ne_zero_of_mul hh
    change vertexCentre (.inl (d.2.2 v.1)) v.2.val j=
      Real.log (incomingLambda (patchCode (finiteGraftedData d)) (blackStub (finiteGraftedData d) v.1)*
        vertexLambdas (.inl (d.2.2 v.1)) v.2.val (j+1))-
      Real.log (incomingLambda (patchCode (finiteGraftedData d)) (blackStub (finiteGraftedData d) v.1)*
        vertexLambdas (.inl (d.2.2 v.1)) v.2.val (j+2))
    have hc : incomingLambda (patchCode (finiteGraftedData d))
        (blackStub (finiteGraftedData d) v.1)≠0 := Real.exp_ne_zero _
    rw [vertexCentre_logRatio _ _ hn j,Real.log_mul hc (hn (j+1)),Real.log_mul hc (hn (j+2))]
    ring

def rawEquiv (q : MarkedCode) (d : FiniteForestSeed)
    (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
    (r : Vertex (.inl (forgetMark q)) → Fin 3) :
    RawPoint (.inl (forgetMark q)) ≃ GraftRawPoint (finiteGraftedData d) where
  toFun x := (e x.1,rotationEquiv (r x.1) x.2)
  invFun y := (e.symm y.1,(rotationEquiv (r (e.symm y.1))).symm y.2)
  left_inv x := by simp
  right_inv y := by simp

lemma raw_side (q : MarkedCode) (d : FiniteForestSeed)
    (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
    (r : Vertex (.inl (forgetMark q)) → Fin 3)
    (v : Vertex (.inl (forgetMark q))) (j : Fin 3) (s : ℝ) :
    rawEquiv q d e r (v,triangleSide j s)=(e v,triangleSide (turnSide (r v) j) s) := by
  change (e v,rotationEquiv (r v) (triangleSide j s))=_
  rw [rotation_side]

lemma diagram_leaf_rotation (q : MarkedCode) (d : FiniteForestSeed)
    (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
    (r : Vertex (.inl (forgetMark q)) → Fin 3)
    (hLeaf : ∀ v,IsLeaf (.inl (forgetMark q)) v ↔ forestLeaf d (e v))
    (hPair : ∀ v w j k,Paired (.inl (forgetMark q)) v j w k ↔
      forestPaired d (e v) (turnSide (r v) j) (e w) (turnSide (r w) k))
    (v : Vertex (.inl (forgetMark q))) (hv : IsLeaf (.inl (forgetMark q)) v) : r v=0 := by
  obtain ⟨w,k,hp⟩ := finite_leaf_has_pair (forgetMark q) v hv
  exact turnSide_zero_forces _
    (forest_leaf_paired_zero d _ _ _ _ ((hLeaf v).mp hv) ((hPair v w 0 k).mp hp))

lemma diagram_lambda_nonzero (q : MarkedCode) (d : FiniteForestSeed)
    (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
    (r : Vertex (.inl (forgetMark q)) → Fin 3) (gauge : ℝ) (hg : 0<gauge)
    (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
    (hLambda : ∀ v j,forestLambda d (e v) (turnSide (r v) j)=
      gauge*vertexLambdas (.inl (forgetMark q)) v j)
    (v : GraftVertex (finiteGraftedData d)) (j : Fin 3) : forestLambda d v j≠0 := by
  obtain ⟨u,rfl⟩ := e.surjective v
  obtain ⟨k,hk⟩ := (portRotation (r u)).surjective j
  rw [portRotation_apply] at hk
  rw [←hk,hLambda u k]
  exact mul_ne_zero (ne_of_gt hg) (ne_of_gt (vertexLambdas_positive (.inl (forgetMark q)) hq u k))

lemma diagram_centres (q : MarkedCode) (d : FiniteForestSeed)
    (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
    (r : Vertex (.inl (forgetMark q)) → Fin 3) (gauge : ℝ) (hg : 0<gauge)
    (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
    (hLambda : ∀ v j,forestLambda d (e v) (turnSide (r v) j)=
      gauge*vertexLambdas (.inl (forgetMark q)) v j)
    (v : Vertex (.inl (forgetMark q))) (j : Fin 3) :
    forestCentre d (e v) (turnSide (r v) j)=vertexCentre (.inl (forgetMark q)) v j := by
  have hn (k : Fin 3) := ne_of_gt (vertexLambdas_positive (.inl (forgetMark q)) hq v k)
  rw [forestCentre_logRatio d (e v) (diagram_lambda_nonzero q d e r gauge hg hq hLambda (e v)),
    ←turnSide_add (r v) j 1,←turnSide_add (r v) j 2,hLambda v (j+1),hLambda v (j+2),
    Real.log_mul (ne_of_gt hg) (hn (j+1)),Real.log_mul (ne_of_gt hg) (hn (j+2)),
    vertexCentre_logRatio _ _ hn j]
  ring

end WP.V5.Brownian.BC.FiniteForestGeometry
