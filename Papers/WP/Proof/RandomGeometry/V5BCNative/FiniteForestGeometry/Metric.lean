import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGeometry.Gluing

/-! Exact ORIGINAL finite-chain metrics from the actual full finite diagram.
The graft regularity and quotient isometry are derived, never assumed. -/
noncomputable section
open scoped ENNReal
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

lemma actual_link (x y : RawPoint (.inl (forgetMark q))) :
    linkCost (.inl (forgetMark q)) x y=
      graftedLinkCost (finiteGraftedData d) (rawEquiv q d e r x) (rawEquiv q d e r y) := by
  classical
  have hh := (actual_diagram_symmetric_glue q d e r gauge hg hq hLeaf hPair hLambda x y).symm
  unfold linkCost graftedLinkCost
  rw [if_congr hh rfl rfl]
  by_cases hG : graftedGluePair (finiteGraftedData d) (rawEquiv q d e r x) (rawEquiv q d e r y) ∨
      graftedGluePair (finiteGraftedData d) (rawEquiv q d e r y) (rawEquiv q d e r x)
  · simp only [hG,↓reduceIte]
  · simp only [hG,↓reduceIte]
    by_cases hv : x.1=y.1
    · have he : (rawEquiv q d e r x).1=(rawEquiv q d e r y).1 := congrArg e hv
      simp only [hv,he,↓reduceIte]
      change edist x.2.val y.2.val=edist (rotationEquiv (r x.1) x.2).val
        (rotationEquiv (r y.1) y.2).val
      rw [←congrArg r hv]
      exact ((rotation_isometry (r x.1)).edist_eq x.2 y.2).symm
    · have he : (rawEquiv q d e r x).1≠(rawEquiv q d e r y).1 := fun h => hv (e.injective h)
      simp only [hv,he,↓reduceIte]

lemma actual_chainEDistance (x y : RawPoint (.inl (forgetMark q))) :
    chainEDistance (.inl (forgetMark q)) x y=
      graftedChainEDistance (finiteGraftedData d) (rawEquiv q d e r x) (rawEquiv q d e r y) := by
  classical
  unfold chainEDistance graftedChainEDistance
  apply iInf_congr
  intro n
  have he : Function.Surjective (fun p : Fin (n+1) → RawPoint (.inl (forgetMark q)) =>
      fun i => rawEquiv q d e r (p i)) := by
    intro z
    refine ⟨fun i => (rawEquiv q d e r).symm (z i),?_⟩
    funext i
    exact (rawEquiv q d e r).apply_symm_apply (z i)
  rw [←he.iInf_comp]
  apply iInf_congr
  intro p
  simp only [(rawEquiv q d e r).injective.eq_iff]
  split_ifs
  · exact Finset.sum_congr rfl (fun i _ => actual_link q d e r gauge hg hq hLeaf hPair hLambda _ _)
  · rfl

lemma actual_chainDistance (x y : RawPoint (.inl (forgetMark q))) :
    chainDistance (.inl (forgetMark q)) x y=
      graftedChainDistance (finiteGraftedData d) (rawEquiv q d e r x) (rawEquiv q d e r y) :=
  congrArg ENNReal.toReal (actual_chainEDistance q d e r gauge hg hq hLeaf hPair hLambda x y)

lemma actual_chainEDistance_symm (x y : GraftRawPoint (finiteGraftedData d)) :
    graftedChainEDistance (finiteGraftedData d) x y=
      chainEDistance (.inl (forgetMark q)) ((rawEquiv q d e r).symm x) ((rawEquiv q d e r).symm y) := by
  simpa only [(rawEquiv q d e r).apply_symm_apply] using
    (actual_chainEDistance q d e r gauge hg hq hLeaf hPair hLambda
      ((rawEquiv q d e r).symm x) ((rawEquiv q d e r).symm y)).symm

lemma actual_chainDistance_symm (x y : GraftRawPoint (finiteGraftedData d)) :
    graftedChainDistance (finiteGraftedData d) x y=
      chainDistance (.inl (forgetMark q)) ((rawEquiv q d e r).symm x) ((rawEquiv q d e r).symm y) :=
  congrArg ENNReal.toReal (actual_chainEDistance_symm q d e r gauge hg hq hLeaf hPair hLambda x y)

theorem actualGraftRegularity (R : ChainMetricRegularity (.inl (forgetMark q))) :
    GraftMetricRegularity (finiteGraftedData d) where
  finite x y := (actual_chainEDistance_symm q d e r gauge hg hq hLeaf hPair hLambda x y).symm ▸ R.finite _ _
  self x := (actual_chainDistance_symm q d e r gauge hg hq hLeaf hPair hLambda x x).trans (R.self _)
  symm x y := (actual_chainDistance_symm q d e r gauge hg hq hLeaf hPair hLambda x y).trans
    ((R.symm _ _).trans (actual_chainDistance_symm q d e r gauge hg hq hLeaf hPair hLambda y x).symm)
  triangle x y z := by
    rw [actual_chainDistance_symm q d e r gauge hg hq hLeaf hPair hLambda x z,
      actual_chainDistance_symm q d e r gauge hg hq hLeaf hPair hLambda x y,
      actual_chainDistance_symm q d e r gauge hg hq hLeaf hPair hLambda y z]
    exact R.triangle _ _ _

def actualSurfaceIsometry (R : ChainMetricRegularity (.inl (forgetMark q))) :
    GluedSurface (.inl (forgetMark q)) R ≃ᵢ
      GraftedSurface (finiteGraftedData d) (actualGraftRegularity q d e r gauge hg hq hLeaf hPair hLambda R) := by
  let := chainPremetric (.inl (forgetMark q)) R
  let := graftPremetric (finiteGraftedData d) (actualGraftRegularity q d e r gauge hg hq hLeaf hPair hLambda R)
  let er : RawPoint (.inl (forgetMark q)) ≃ᵢ GraftRawPoint (finiteGraftedData d) := {
    rawEquiv q d e r with
    isometry_toFun := Isometry.of_dist_eq (fun x y =>
      (actual_chainDistance q d e r gauge hg hq hLeaf hPair hLambda x y).symm)}
  exact {
    toFun := SeparationQuotient.map er
    invFun := SeparationQuotient.map er.symm
    left_inv x := by
      obtain ⟨x,rfl⟩ := SeparationQuotient.surjective_mk x
      rw [SeparationQuotient.map_mk er.isometry.uniformContinuous,
        SeparationQuotient.map_mk er.symm.isometry.uniformContinuous,er.symm_apply_apply]
    right_inv y := by
      obtain ⟨y,rfl⟩ := SeparationQuotient.surjective_mk y
      rw [SeparationQuotient.map_mk er.symm.isometry.uniformContinuous,
        SeparationQuotient.map_mk er.isometry.uniformContinuous,er.apply_symm_apply]
    isometry_toFun := by
      apply Isometry.of_dist_eq
      intro x y
      obtain ⟨x,rfl⟩ := SeparationQuotient.surjective_mk x
      obtain ⟨y,rfl⟩ := SeparationQuotient.surjective_mk y
      rw [SeparationQuotient.map_mk er.isometry.uniformContinuous,
        SeparationQuotient.map_mk er.isometry.uniformContinuous]
      change graftedChainDistance (finiteGraftedData d) (rawEquiv q d e r x) (rawEquiv q d e r y)=
        chainDistance (.inl (forgetMark q)) x y
      exact (actual_chainDistance q d e r gauge hg hq hLeaf hPair hLambda x y).symm }

lemma actualSurface_projection (R : ChainMetricRegularity (.inl (forgetMark q)))
    (x : RawPoint (.inl (forgetMark q))) :
    actualSurfaceIsometry q d e r gauge hg hq hLeaf hPair hLambda R (glueProjection (.inl (forgetMark q)) R x)=
      graftProjection (finiteGraftedData d) (actualGraftRegularity q d e r gauge hg hq hLeaf hPair hLambda R)
        (rawEquiv q d e r x) := by
  let := chainPremetric (.inl (forgetMark q)) R
  let := graftPremetric (finiteGraftedData d) (actualGraftRegularity q d e r gauge hg hq hLeaf hPair hLambda R)
  let er : RawPoint (.inl (forgetMark q)) ≃ᵢ GraftRawPoint (finiteGraftedData d) := {
    rawEquiv q d e r with
    isometry_toFun := Isometry.of_dist_eq (fun x y =>
      (actual_chainDistance q d e r gauge hg hq hLeaf hPair hLambda x y).symm)}
  exact SeparationQuotient.map_mk er.isometry.uniformContinuous x

end Diagram
end WP.V5.Brownian.BC.FiniteForestGeometry
