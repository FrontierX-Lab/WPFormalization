import Papers.WP.Proof.Tight.JointTightBridgeDown
import Papers.WP.Proof.Local.TightReturnRead
import Papers.WP.Proof.Geometry.HyperbolicSimpleGeodesic
import Papers.WP.Proof.Geometry.HyperbolicDisjointAxisClasses
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! Straighten both simple oriented boundary loops inside the fixed chamber.
The deck labels and the common chamber are preserved. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightReturnDown
open Set Function
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover WP.V5.Local.BorderedSource
open WP.V5.Local.ParabolicCut WP.V5.Stage1.FirstExteriorArc WP.V5.Stage1.CoherentLift
open WP.V5.BoundaryRelabelProposal
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

variable {Γ : SurfaceGroup} {m : ℕ} (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Loop" => ClosedLoop (WP.Geometry.HyperbolicModel.OrbitSurface l.group)

omit [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] in
theorem hyperbolic (d : Deck Γ) (hd : IsAxial (d : PSL2)) :
    2 < |Matrix.trace ((l.equivalence.symm d : SL(2, ℝ)).val)| := by
  have hm : (QuotientGroup.mk (l.equivalence.symm d : SL(2, ℝ)) : PSL2) = (d : PSL2) :=
    (l.projects _).trans (congrArg Subtype.val (l.equivalence.apply_symm_apply _))
  exact (isAxial_mk_iff _).mp (hm.symm ▸ hd)

theorem simple (d : Deck Γ) (hd : IsAxial (d : PSL2)) (f : Loop) (hf : f.Simple)
    (hr : TightReturn.Reads f (l.equivalence.symm d)) :
    ∃ a : ActualSimpleOriginalCurve Γ, a.val.deck = d ∧
      a.val.axis = hyperbolicAxis (l.equivalence.symm d) (hyperbolic l d hd) := by
  obtain ⟨F,hF,he⟩ := hr
  let γ := l.equivalence.symm d
  have hγ := hyperbolic l d hd
  have hp := primitive_of_simple_hyperbolic_lift l.group f hf F (congrFun hF) γ he hγ
  have hi := simple_hyperbolicAxis_injOn l.group f hf F (congrFun hF) γ he hγ
  let a : PSLAxis Γ :=
    ⟨d,hyperbolicAxis γ hγ,isometry_hyperbolicAxis γ hγ,
      translationLength γ,translationLength_pos γ hγ,fun t => by
        have h : (d : PSL2) • hyperbolicAxis γ hγ t =
            (γ : SL(2, ℝ)) • hyperbolicAxis γ hγ t := by
          rw [← lift_action,l.equivalence.apply_symm_apply]
        rw [h]
        exact hyperbolicAxis_translates γ hγ t,by
        intro b n hn hpow
        exact hp (l.equivalence.symm b) n hn (by rw [← map_pow,hpow])⟩
  refine ⟨⟨a,?_⟩,rfl,rfl⟩
  intro s hs t ht hst
  apply hi hs ht
  obtain ⟨b,hb⟩ := (projection_eq_iff Γ _ _).mp hst
  apply (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff l.group _ _).mpr
  refine ⟨l.equivalence.symm b,?_⟩
  change (l.equivalence.symm b : SL(2, ℝ)) • a.axis s = a.axis t
  rw [← lift_action,l.equivalence.apply_symm_apply]
  exact hb

theorem descend (A : Fin m → PSLAxis Γ) (ha : IsSimpleCut Γ A) (c : Vertex Γ A)
    (d e : Deck Γ) (hd : d • c = c) (he : e • c = c)
    (hdx : IsAxial (d : PSL2)) (hex : IsAxial (e : PSL2))
    (h : TightReturn.Drawn (l.equivalence.symm d) (l.equivalence.symm e)) :
    ∃ u v : ActualSimpleOriginalCurve Γ, u.val.deck = d ∧ v.val.deck = e ∧
      (Disjoint (pslAxisTrace Γ u.val) (pslAxisTrace Γ v.val) ∨ pslConjugateOrInverse d e) ∧
      (∀ i, Disjoint (pslAxisTrace Γ u.val) (pslAxisTrace Γ (A i)) ∨
        pslConjugateOrInverse d (A i).deck) ∧
      ∀ i, Disjoint (pslAxisTrace Γ v.val) (pslAxisTrace Γ (A i)) ∨
        pslConjugateOrInverse e (A i).deck := by
  obtain ⟨f,g,hf,hg,hfg,hr,hs⟩ := h
  obtain ⟨u,hu,hu'⟩ := simple l d hdx f hf hr
  obtain ⟨v,hv,hv'⟩ := simple l e hex g hg hs
  have hd' := TightBridgeDown.meeting_cut A ha c d u.val hu
    (TightBridgeDown.locate A ha c d hd hdx)
  have he' := TightBridgeDown.meeting_cut A ha c e v.val hv
    (TightBridgeDown.locate A ha c e he hex)
  rw [hu] at hd'
  rw [hv] at he'
  refine ⟨u,v,hu,hv,?_,hd',he'⟩
  apply or_iff_not_imp_right.mpr
  intro hn
  obtain ⟨F,hF,hf'⟩ := hr
  obtain ⟨G,hG,hg'⟩ := hs
  rw [pslAxisTrace,pslAxisTrace,hu',hv',Set.disjoint_left]
  rintro _ ⟨_,⟨s,rfl⟩,rfl⟩ ⟨_,⟨t,rfl⟩,h⟩
  obtain ⟨b,hb⟩ := (projection_eq_iff Γ _ _).mp h
  have hh : hyperbolicAxis (l.equivalence.symm d) (hyperbolic l d hdx) s =
      (l.equivalence.symm b : SL(2, ℝ)) •
        hyperbolicAxis (l.equivalence.symm e) (hyperbolic l e hex) t := by
    rw [← lift_action,l.equivalence.apply_symm_apply]
    exact hb.symm
  obtain ⟨a,h|h⟩ := conjugateOrInverse_of_disjoint_straight_axes_meet l.group
    f g hf hg F G (congrFun hF) (congrFun hG) _ _ hf' hg'
    (hyperbolic l d hdx) (hyperbolic l e hex) hfg (l.equivalence.symm b) s t hh
  · apply hn
    refine ⟨l.equivalence a,Or.inl ?_⟩
    simpa only [map_mul,map_inv,MulEquiv.apply_symm_apply] using congrArg l.equivalence h
  apply hn
  refine ⟨l.equivalence a,Or.inr ?_⟩
  simpa only [map_mul,map_inv,MulEquiv.apply_symm_apply] using congrArg l.equivalence h

end WP.V5.GenuineChildCut.TightReturnDown
end
