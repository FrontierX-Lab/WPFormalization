import Papers.WP.Proof.Local.ActualSignedCarrierExpansion.Spatial
import Papers.WP.Proof.Local.RootedWindowBijection.Summation

/-! Bounded source Window tests on EVERY actual ordered rooted cut:
absolute finiteness, actual signed integrability and NN parts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.SignedRecords
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WordLines WP.V5.Local.TupleIntegral
open WP.V5.BoundedCodes WP.V5.CutSupport WP.V5.ActualSupportFunctor WP.V5.ActualSignedFibre
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.WindowRecords WP.V5.RootedWindows WP.V5.SignedWP
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface)) {n r:ℕ} (beta:Fin n≃ParabolicCuspClass l.group) {W:ℝ}

def orderedRootGroup (a:OrderedRoot B hc l beta r W) : CoreGroup :=
  actualComponentCoreGroup B hc h l (nativeTuple B hc l a.1)
    (nativeTuple_injective B hc l a.1) (nativeTuple_simple B hc l a.1)
    (nativeTuple_disjoint B hc l a.1) beta a.2.val

theorem orderedRootGroup_from (a:UnlabelledWindow B hc l beta r W) :
    orderedRootGroup B hc h l beta (fromUnlabelled B hc l beta a)=
      starGroup B hc l beta h a.1 :=
  actual_window_group_over_record B hc h l beta a.1 a.2.val a.2.property

theorem orderedRootGroup_to (a:OrderedRoot B hc l beta r W) :
    orderedRootGroup B hc h l beta a=starGroup B hc l beta h (toUnlabelled B hc l beta a).1 := by
  have he:=congrArg (orderedRootGroup B hc h l beta) (fromUnlabelled_toUnlabelled B hc l beta a)
  exact he.symm.trans (orderedRootGroup_from B hc h l beta (toUnlabelled B hc l beta a))

theorem actual_ordered_window_parts (a:OrderedRoot B hc l beta r W) (R:ℝ) (hR:0≤R) (j:ℕ)
    (f:WindowTuple R j→ℝ) (hf:Measurable f) (C:ℝ) (hC:0≤C) (hfC:∀t,|f t|≤C) :
    let Gamma:=orderedRootGroup B hc h l beta a
    actualFibre R j (fun t=>ENNReal.ofReal |extendWindowTest f t|) Gamma≠⊤ ∧
    actualFibre R j (fun t=>ENNReal.ofReal (extendWindowTest f t)) Gamma≠⊤ ∧
    actualFibre R j (fun t=>ENNReal.ofReal (-extendWindowTest f t)) Gamma≠⊤ ∧
    Integrable (signedFrameValue Gamma R j (extendWindowTest f)) (frameMeasure Gamma.val) ∧
    signedFibre Gamma R j (extendWindowTest f)=
      (actualFibre R j (fun t=>ENNReal.ofReal (extendWindowTest f t)) Gamma).toReal-
      (actualFibre R j (fun t=>ENNReal.ofReal (-extendWindowTest f t)) Gamma).toReal := by
  dsimp only
  let q:=(toUnlabelled B hc l beta a).1
  let P:=fun Gamma:CoreGroup=>
    actualFibre R j (fun t=>ENNReal.ofReal |extendWindowTest f t|) Gamma≠⊤ ∧
    actualFibre R j (fun t=>ENNReal.ofReal (extendWindowTest f t)) Gamma≠⊤ ∧
    actualFibre R j (fun t=>ENNReal.ofReal (-extendWindowTest f t)) Gamma≠⊤ ∧
    Integrable (signedFrameValue Gamma R j (extendWindowTest f)) (frameMeasure Gamma.val) ∧
    signedFibre Gamma R j (extendWindowTest f)=
      (actualFibre R j (fun t=>ENNReal.ofReal (extendWindowTest f t)) Gamma).toReal-
      (actualFibre R j (fun t=>ENNReal.ofReal (-extendWindowTest f t)) Gamma).toReal
  have hp:=actual_star_window_parts B hc h l beta q R hR j f hf C hC hfC
  have hP:P (starGroup B hc l beta h q):=
    ⟨hp.1,actual_signed_parts _ R j _ (measurable_extendWindowTest f hf) hp.1⟩
  exact (orderedRootGroup_to B hc h l beta a).symm ▸ hP

end WP.V5.SignedRecords
