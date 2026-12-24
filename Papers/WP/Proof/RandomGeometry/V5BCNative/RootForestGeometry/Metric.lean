import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestGeometry.GlueTransport

/-! Equality of ALL finite chain costs and the derived quotient isometry.
Regularity concerns exactly these original formulas. -/
noncomputable section
open scoped ENNReal
namespace WP.V5.Brownian.BC.RootForestGeometry
open Common VertexRoot RootForestEdges
open WP.V5.Brownian.BC.Geometry CyclicReroot

section Diagram
variable (c : Code) (g : GraftedData) (e : Vertex c ≃ GraftVertex g)
  (hLeaf : ∀ v,IsLeaf c v ↔ graftLeaf g (e v))
  (hPair : ∀ v w j k,Paired c v j w k ↔ graftPaired g (e v) j (e w) k)
  (hCentre : ∀ v j,graftCentre g (e v) j=vertexCentre c v j)
include hLeaf hPair hCentre

lemma actual_link (x y : RawPoint c) :
    linkCost c x y=
      graftedLinkCost g (rawEquiv c g e x) (rawEquiv c g e y) := by
  classical
  have hh := (diagram_symmetric_glue c g e hLeaf hPair hCentre x y).symm
  unfold linkCost graftedLinkCost
  rw [if_congr hh rfl rfl]
  by_cases hG : graftedGluePair g (rawEquiv c g e x) (rawEquiv c g e y) ∨
      graftedGluePair g (rawEquiv c g e y) (rawEquiv c g e x)
  · simp only [hG,↓reduceIte]
  · simp only [hG,↓reduceIte]
    by_cases hv : x.1=y.1
    · have he : (rawEquiv c g e x).1=(rawEquiv c g e y).1 := congrArg e hv
      simp only [hv,he,↓reduceIte]
      rfl
    · have he : (rawEquiv c g e x).1≠(rawEquiv c g e y).1 := fun h => hv (e.injective h)
      simp only [hv,he,↓reduceIte]

lemma actual_chainEDistance (x y : RawPoint c) :
    chainEDistance c x y=
      graftedChainEDistance g (rawEquiv c g e x) (rawEquiv c g e y) := by
  classical
  unfold chainEDistance graftedChainEDistance
  apply iInf_congr
  intro n
  have he : Function.Surjective (fun p : Fin (n+1) → RawPoint c =>
      fun i => rawEquiv c g e (p i)) := by
    intro z
    refine ⟨fun i => (rawEquiv c g e).symm (z i),?_⟩
    funext i
    exact (rawEquiv c g e).apply_symm_apply (z i)
  rw [←he.iInf_comp]
  apply iInf_congr
  intro p
  simp only [(rawEquiv c g e).injective.eq_iff]
  split_ifs
  · exact Finset.sum_congr rfl (fun i _ => actual_link c g e hLeaf hPair hCentre _ _)
  · rfl

lemma actual_chainDistance (x y : RawPoint c) :
    chainDistance c x y=
      graftedChainDistance g (rawEquiv c g e x) (rawEquiv c g e y) :=
  congrArg ENNReal.toReal (actual_chainEDistance c g e hLeaf hPair hCentre x y)

lemma actual_chainEDistance_symm (x y : GraftRawPoint g) :
    graftedChainEDistance g x y=
      chainEDistance c ((rawEquiv c g e).symm x) ((rawEquiv c g e).symm y) := by
  simpa only [(rawEquiv c g e).apply_symm_apply] using
    (actual_chainEDistance c g e hLeaf hPair hCentre
      ((rawEquiv c g e).symm x) ((rawEquiv c g e).symm y)).symm

lemma actual_chainDistance_symm (x y : GraftRawPoint g) :
    graftedChainDistance g x y=
      chainDistance c ((rawEquiv c g e).symm x) ((rawEquiv c g e).symm y) :=
  congrArg ENNReal.toReal (actual_chainEDistance_symm c g e hLeaf hPair hCentre x y)

theorem actualGraftRegularity (R : ChainMetricRegularity c) :
    GraftMetricRegularity g where
  finite x y := (actual_chainEDistance_symm c g e hLeaf hPair hCentre x y).symm ▸ R.finite _ _
  self x := (actual_chainDistance_symm c g e hLeaf hPair hCentre x x).trans (R.self _)
  symm x y := (actual_chainDistance_symm c g e hLeaf hPair hCentre x y).trans
    ((R.symm _ _).trans (actual_chainDistance_symm c g e hLeaf hPair hCentre y x).symm)
  triangle x y z := by
    rw [actual_chainDistance_symm c g e hLeaf hPair hCentre x z,
      actual_chainDistance_symm c g e hLeaf hPair hCentre x y,
      actual_chainDistance_symm c g e hLeaf hPair hCentre y z]
    exact R.triangle _ _ _

def actualSurfaceIsometry (R : ChainMetricRegularity c) :
    GluedSurface c R ≃ᵢ
      GraftedSurface g (actualGraftRegularity c g e hLeaf hPair hCentre R) := by
  let := chainPremetric c R
  let := graftPremetric g (actualGraftRegularity c g e hLeaf hPair hCentre R)
  let er : RawPoint c ≃ᵢ GraftRawPoint g := {
    rawEquiv c g e with
    isometry_toFun := Isometry.of_dist_eq (fun x y =>
      (actual_chainDistance c g e hLeaf hPair hCentre x y).symm)}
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
      change graftedChainDistance g (rawEquiv c g e x) (rawEquiv c g e y)=
        chainDistance c x y
      exact (actual_chainDistance c g e hLeaf hPair hCentre x y).symm }

lemma actualSurface_projection (R : ChainMetricRegularity c)
    (x : RawPoint c) :
    actualSurfaceIsometry c g e hLeaf hPair hCentre R (glueProjection c R x)=
      graftProjection g (actualGraftRegularity c g e hLeaf hPair hCentre R)
        (rawEquiv c g e x) := by
  let := chainPremetric c R
  let := graftPremetric g (actualGraftRegularity c g e hLeaf hPair hCentre R)
  let er : RawPoint c ≃ᵢ GraftRawPoint g := {
    rawEquiv c g e with
    isometry_toFun := Isometry.of_dist_eq (fun x y =>
      (actual_chainDistance c g e hLeaf hPair hCentre x y).symm)}
  exact SeparationQuotient.map_mk er.isometry.uniformContinuous x

end Diagram
end WP.V5.Brownian.BC.RootForestGeometry
