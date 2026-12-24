import Papers.WP.Proof.Local.ActualStarCutoff.Native
import Papers.WP.Proof.Local.ActualCutRootWP.IdentifiedSum

/-! The actual full-support root sum is the invariant child-moduli
observable for the SAME identified family. No arbitrary Fin root is assumed
Aut-invariant, and no fibre equality is a new source input. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.ActualStarCutoff
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.CutRootWP
open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.ActualSupportFunctor WP.V5.RootedWindows
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicCusps
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
  {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (S:ClassicalBorderedSlices W0)
  {g n r:ℕ} (D:MulticurveCutData n r) (W:ℝ)
  (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c)) (hg:WP.Stable g n)
  (F:∀p:ActualPoint A hcA beta D W,PieceTuple (G:=G) D (actualLengths A hcA beta D W p).val)
  (p:ActualPoint A hcA beta D W)
local instance identifiedCutoffDiscrete:DiscreteTopology (chosenSourceLift (A.model g n p.1).surface).group:=
  source_lift_discrete (A.model g n p.1).surface _
local instance identifiedCutoffFree:IsCancelSMul (chosenSourceLift (A.model g n p.1).surface).group ℍ:=
  source_lift_free (A.model g n p.1).surface _
local notation "B"=>A.model g n p.1
local notation "l"=>chosenSourceLift (A.model g n p.1).surface
local notation "s"=>p.2.val
local notation "h"=>SB.regularity g n hg p.1

include hg in
/-- For a TRUE actual cut with any bad edge, ALL legitimate star-child
fibres vanish at the SAME produced child tuple. No arbitrary child gluing
or measurable pointwise selector is assumed. -/
theorem identified_observable_zero
    (hF:PointwiseReindexedFamily A hcA beta D W W0 S st F)
    (M:ℕ)(R:ℝ)(hR:0≤R)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
    (hBad:∃e:Fin r,4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)<(actualLengths A hcA beta D W p).val e) :
    carrierObservable W0 S D st M R j f hf (decode A hcA beta D W W0 S st F p)=0 := by
  obtain ⟨a,hIdent⟩:=hF p
  rw [←identified_root_sum A hcA W0 S D W beta st hg F p a hIdent M R j f hf]
  apply Finset.sum_eq_zero
  intro c _hc
  by_cases hc:legitimateRoot (actualDescriptor A hcA beta D W p) M c
  · rw [ite_eq_left hc]
    apply actual_component_NN_zero (B) (hcA g n p.1) h l
      (nativeTuple (B) (hcA g n p.1) l s) (nativeTuple_injective (B) (hcA g n p.1) l s)
      (nativeTuple_simple (B) (hcA g n p.1) l s) (nativeTuple_disjoint (B) (hcA g n p.1) l s)
      (beta p.1) c hc.1 R hR j _ f hf
    obtain ⟨e,he⟩:=hBad
    refine ⟨e,?_⟩
    simpa only [actualLengths,WP.V5.Stage1.OriginalMarkedCut.sourceCurve,nativeTuple,Equiv.symm_apply_apply] using he
  · exact ite_eq_right hc

end WP.V5.ActualStarCutoff
