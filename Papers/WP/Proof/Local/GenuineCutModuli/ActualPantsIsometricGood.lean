import Papers.WP.Proof.Local.GenuineCutModuli.ActualPantsIsometricRejection

/-! Conjugacy invariance of the full native good-pants test, including its competitors. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.LiteralCutTransplant

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.WordGraphBorel
open WP.V5.Local.AxisIntersection WP.V5.Local.SamplingCounting WP.V5.Local.WindowGroup
open WP.External.HyperbolicPacking

variable {Γ Δ : SurfaceGroup} {E : DeckIsometry}

private theorem inverse_isometric_word (h : IsometricDeckConjugacy Γ Δ E)
    (a : Deck Γ) :
    isometricDeckEquiv Δ Γ E.symm (isometricDeckConjugacy_symm h)
      (isometricDeckEquiv Γ Δ E h a) = a := by
  apply Subtype.ext
  apply pslToIsometryHom_injective
  rw [isometricDeckEquiv_hom,isometricDeckEquiv_hom]
  change E⁻¹ * (E * pslToIsometryHom a * E⁻¹) * (E⁻¹)⁻¹ = _
  group

private theorem inverse_isometric_side (p : WaistSideRoot)
    (h : IsometricDeckConjugacy p.val.1.1 Δ E) :
    isometricWaistSideRoot (isometricWaistSideRoot p Δ E h) p.val.1.1 E.symm
      (isometricDeckConjugacy_symm h) = p := by
  apply Subtype.ext
  exact Prod.ext (Prod.ext rfl (congrArg Subtype.val
    (inverse_isometric_word h ⟨p.val.1.2,p.property.1⟩))) (E.symm_apply_apply _)

private theorem nativeGood_map (h : IsometricDeckConjugacy Γ Δ E)
    (l : SL2Lift (Deck Γ)) (m : SL2Lift (Deck Δ)) (a : Deck Γ) (S R : ℝ) :
    (Γ,(a : PSL2)) ∈ nativeGoodPantsEvent S R univ →
      (Δ,(isometricDeckEquiv Γ Δ E h a : PSL2)) ∈ nativeGoodPantsEvent S R univ := by
  rintro ⟨ha,_,⟨⟨x,y⟩,hp⟩,he,ht,hc,hn⟩
  change x = (Γ,(a : PSL2)) at he
  subst x
  let p : WaistSideRoot := ⟨((Γ,(a : PSL2)),y),hp⟩
  let q := isometricWaistSideRoot p Δ E h
  refine ⟨(nativeCandidateWaist_isometry h a S).mpr ha,mem_univ _,q,rfl,
    (nativeTwoCuspPantsRoot_isometry p h l m).mpr ht,?_,?_⟩
  · intro hbad
    have ht' := nativeCollision_map q (isometricDeckConjugacy_symm h) R hbad
    rw [inverse_isometric_side p h] at ht'
    exact hc ht'
  · intro hbad
    have ht' := nativeClose_map q (isometricDeckConjugacy_symm h) m l S R hbad
    rw [inverse_isometric_side p h] at ht'
    exact hn ht'

theorem nativeGoodPantsEvent_isometry (h : IsometricDeckConjugacy Γ Δ E)
    (l : SL2Lift (Deck Γ)) (m : SL2Lift (Deck Δ)) (a : Deck Γ) (S R : ℝ) :
    (Δ,(isometricDeckEquiv Γ Δ E h a : PSL2)) ∈ nativeGoodPantsEvent S R univ ↔
      (Γ,(a : PSL2)) ∈ nativeGoodPantsEvent S R univ := by
  refine ⟨?_,nativeGood_map h l m a S R⟩
  intro ht
  have hb := nativeGood_map (isometricDeckConjugacy_symm h) m l _ S R ht
  rwa [inverse_isometric_word h] at hb

end WP.V5.Stage1.LiteralCutTransplant
