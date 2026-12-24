import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeCount
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.GoodPantsBorelEvent

/-! Isometric transport for the exact K.11 predicates on rooted sides. -/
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

theorem nativeCandidateWaist_isometry (h : IsometricDeckConjugacy Γ Δ E)
    (a : Deck Γ) (S : ℝ) :
    nativeCandidateWaist S (Δ,(isometricDeckEquiv Γ Δ E h a : PSL2)) ↔
      nativeCandidateWaist S (Γ,(a : PSL2)) := by
  unfold nativeCandidateWaist
  dsimp only
  rw [primitive_isometricDeckEquiv_iff h,axial_isometricDeckEquiv_iff h]
  by_cases ha : IsAxial (a : PSL2)
  · rw [simple_isometricDeckEquiv_iff h a ha,pslWaistLength_isometricDeckEquiv h a ha]
  simp only [ha,false_and,and_false]

theorem nativeTwoCuspPantsRoot_isometry (p : WaistSideRoot)
    (h : IsometricDeckConjugacy p.val.1.1 Δ E)
    (l : SL2Lift (Deck p.val.1.1)) (m : SL2Lift (Deck Δ)) :
    nativeTwoCuspPantsRoot (isometricWaistSideRoot p Δ E h) ↔ nativeTwoCuspPantsRoot p := by
  have hw := waistSideGroup_isometricWaistSideRoot p Δ E h
  unfold nativeTwoCuspPantsRoot
  rw [waistOpenSideArea_isometricWaistSideRoot p Δ E h l m,
    hasAtLeastCuspClasses_isometricDeckConjugacy_iff hw,
    hasAtLeastCuspClasses_isometricDeckConjugacy_iff hw]

theorem nativeWaistGap_isometry (p q : WaistSideRoot)
    (h : IsometricDeckConjugacy p.val.1.1 Δ E) (j : IsometricDeckConjugacy q.val.1.1 Δ E) :
    nativeWaistGap (isometricWaistSideRoot p Δ E h) (isometricWaistSideRoot q Δ E j) =
      nativeWaistGap p q := by
  let e := isometricDeckEquiv p.val.1.1 Δ E h
  unfold nativeWaistGap
  rw [waistLiftSide_isometricWaistSideRoot,waistLiftSide_isometricWaistSideRoot]
  congr 1
  ext d
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,a,ha,hD⟩
    obtain ⟨b,hb⟩ := e.surjective ⟨a,ha⟩
    have he : E ((b : PSL2) • y) = a • E y := by
      rw [isometricDeckEquiv_action _ Δ E h b y,hb]
    exact ⟨x,hx,y,hy,b,b.property,(E.dist_eq _ _).symm.trans (by rw [he]; exact hD)⟩
  · rintro ⟨x,hx,y,hy,a,ha,rfl⟩
    let b : Deck p.val.1.1 := ⟨a,ha⟩
    refine ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,(e b),(e b).property,?_⟩
    rw [← isometricDeckEquiv_action _ Δ E h b y,E.dist_eq]

end WP.V5.Stage1.LiteralCutTransplant
