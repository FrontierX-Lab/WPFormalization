import Papers.WP.Proof.Local.GenuineCutModuli.ActualPantsIsometricSide

/-! Transport both geometric causes of rejection under an actual change of marking. -/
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

theorem nativeCollision_map (p : WaistSideRoot)
    (h : IsometricDeckConjugacy p.val.1.1 Δ E) (R : ℝ) :
    nativeWaistTubeCollision p R →
      nativeWaistTubeCollision (isometricWaistSideRoot p Δ E h) R := by
  let Γ := p.val.1.1
  let q := isometricWaistSideRoot p Δ E h
  let e := isometricDeckEquiv Γ Δ E h
  have hSide := waistLiftSide_isometricWaistSideRoot p Δ E h
  have hMem (b : Deck Γ) : (e b : PSL2) ∈ (waistSideGroup q).val.group ↔
      (b : PSL2) ∈ (waistSideGroup p).val.group := by
    change (e b : PSL2) ∈ waistSideStabilizer q ↔ (b : PSL2) ∈ waistSideStabilizer p
    rw [mem_waistSideStabilizer_iff, mem_waistSideStabilizer_iff,
      clearWaistChord_iff_lift_component _ _ q.property.2.1,
      clearWaistChord_iff_lift_component _ _ p.property.2.1]
    change ((e b : PSL2) ∈ Δ.val.group ∧ (e b : PSL2) • E p.val.2 ∈ waistLiftSide q) ↔
      ((b : PSL2) ∈ Γ.val.group ∧ (b : PSL2) • p.val.2 ∈ waistLiftSide p)
    rw [hSide, ← isometricDeckEquiv_action Γ Δ E h b p.val.2, E.injective.mem_set_image]
    simp only [(e b).property, b.property, true_and]
  have hDist (x : ℍ) :
      infDist (E x) (closure (waistLiftSide q)) = infDist x (closure (waistLiftSide p)) := by
    have he : E '' closure (waistLiftSide p) = closure (waistLiftSide q) := by
      rw [hSide]
      exact E.toHomeomorph.image_closure _
    rw [← he,infDist_image E.isometry]
  rintro ⟨a,ha,hn,x,hx,hax⟩
  let b : Deck Γ := ⟨a,ha⟩
  refine ⟨e b,(e b).property,fun t => hn ((hMem b).mp t),E x,(hDist x).trans_lt hx,?_⟩
  rw [← isometricDeckEquiv_action _ Δ E h b x]
  exact (hDist _).trans_lt hax

theorem nativeClose_map (p : WaistSideRoot)
    (h : IsometricDeckConjugacy p.val.1.1 Δ E)
    (l : SL2Lift (Deck p.val.1.1)) (m : SL2Lift (Deck Δ)) (S R : ℝ) :
    nativeTooClose S R p → nativeTooClose S R (isometricWaistSideRoot p Δ E h) := by
  rintro ⟨a,ha,hwaist,hne,q,hq,ht,hgap⟩
  let b : Deck p.val.1.1 := ⟨a,ha⟩
  let c : Deck p.val.1.1 := ⟨p.val.1.2,p.property.1⟩
  let e := isometricDeckEquiv p.val.1.1 Δ E h
  refine ⟨e b,(e b).property,(nativeCandidateWaist_isometry h b S).mpr hwaist,
    fun t => hne ((cuspConjugate_isometricDeckEquiv_iff h c b).mp t),?_⟩
  have hG : q.val.1.1 = p.val.1.1 := by
    exact (congrArg Prod.fst hq : q.val.1.1 = (p.val.1.1,a).1)
  have j : IsometricDeckConjugacy q.val.1.1 Δ E := hG.symm ▸ h
  have l' : SL2Lift (Deck q.val.1.1) := hG.symm ▸ l
  refine ⟨isometricWaistSideRoot q Δ E j,?_,
    (nativeTwoCuspPantsRoot_isometry q j l' m).mpr ht,
    (nativeWaistGap_isometry p q h j).trans_le hgap⟩
  refine Prod.ext rfl (pslToIsometryHom_injective ?_)
  change pslToIsometryHom (isometricDeckEquiv q.val.1.1 Δ E j
    ⟨q.val.1.2,q.property.1⟩ : PSL2) = pslToIsometryHom (e b : PSL2)
  rw [isometricDeckEquiv_hom,isometricDeckEquiv_hom]
  exact congrArg ((MulAut.conj E) ∘ pslToIsometryHom) (congrArg Prod.snd hq)

end WP.V5.Stage1.LiteralCutTransplant
