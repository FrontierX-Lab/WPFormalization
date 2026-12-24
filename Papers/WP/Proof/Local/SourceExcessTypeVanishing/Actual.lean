import Papers.WP.Proof.Local.SourceExcessTypeVanishing.Observable
import Papers.WP.Proof.Local.GenuineCutSupport.Native
import Papers.WP.Proof.Local.GenuineCutFamily.ClassicalConsumer

/-! Actual excess-complexity child fibres vanish on the SAME original
cut, without any hypothesis about an arbitrary represented full cover. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.ExcessTypes
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.ActualSupportFunctor WP.V5.NativeRootBudget
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutComponentFamily WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 {g n r:ℕ}(D:MulticurveCutData n r)(W:ℝ)
 (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
  (chosenSourceLift (A.model g n X).surface).group)
 (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))

local instance excessPointLiftDiscrete (X:G.Moduli g n (fun _=>0)):
 DiscreteTopology (chosenSourceLift (A.model g n X).surface).group:=
 source_lift_discrete (A.model g n X).surface (chosenSourceLift (A.model g n X).surface)
local instance excessPointLiftFree (X:G.Moduli g n (fun _=>0)):
 IsCancelSMul (chosenSourceLift (A.model g n X).surface).group ℍ:=
 source_lift_free (A.model g n X).surface (chosenSourceLift (A.model g n X).surface)


/-- The actual geometric root bound is applied only inside the original
complete finite-area parent and its TRUE cut factory. -/
theorem identified_component_excess_zero (hg:WP.Stable g n)
 (p:ActualPoint A hcA beta D W)
 (a:(actualDescriptor A hcA beta D W p).Isomorphism D)
 (F:PieceTuple (G:=G) D (actualLengths A hcA beta D W p).val)
 (c:Fin (actualDescriptor A hcA beta D W p).components)
 (hIdent:ReindexedPieceIdentification A hcA beta D W W0 S st p a c (F (a.vertexEquiv c)))
 (R:ℝ)(hR:0≤R)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
 (hHigh:rootCap R j+2<2*D.genus (a.vertexEquiv c)+D.boundaryCount (a.vertexEquiv c)):
 componentFibre W0 S D st R j f hf (a.vertexEquiv c)
  ⟨actualLengths A hcA beta D W p,F⟩=0:=by
 refine (componentFibre_eq_actual_component A hcA W0 S D W beta st hg p a F c hIdent R j f hf).trans ?_
 by_contra hne
 have hb:=nonzero_component_type_bound (A.model g n p.1) (hcA g n p.1)
  (SB.regularity g n hg p.1) (chosenSourceLift (A.model g n p.1).surface)
  (nativeTuple (A.model g n p.1) (hcA g n p.1) (chosenSourceLift (A.model g n p.1).surface) p.2.val)
  (nativeTuple_injective (A.model g n p.1) (hcA g n p.1) (chosenSourceLift (A.model g n p.1).surface) p.2.val)
  (nativeTuple_simple (A.model g n p.1) (hcA g n p.1) (chosenSourceLift (A.model g n p.1).surface) p.2.val)
  (nativeTuple_disjoint (A.model g n p.1) (hcA g n p.1) (chosenSourceLift (A.model g n p.1).surface) p.2.val)
  (beta p.1) c R hR j f hf hne
 change 2*(actualDescriptor A hcA beta D W p).genus c+
  (actualDescriptor A hcA beta D W p).boundaryCount c≤rootCap R j+2 at hb
 have hb':2*D.genus (a.vertexEquiv c)+D.boundaryCount (a.vertexEquiv c)≤rootCap R j+2:=by
  simpa only [a.genus_eq c,←a.boundaryCount_eq c] using hb
 exact (not_lt_of_ge hb') hHigh


/-- ANY fully identified actual family has identically zero excess sum.
The whole isomorphism and SAME native components are used, not weak tags. -/
theorem identified_excess_zero (hg:WP.Stable g n)
 (F:∀p:ActualPoint A hcA beta D W,PieceTuple (G:=G) D (actualLengths A hcA beta D W p).val)
 (hF:PointwiseReindexedFamily A hcA beta D W W0 S st F)
 (R:ℝ)(hR:0≤R)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
 (p:ActualPoint A hcA beta D W):
 excessObservable W0 S D st R j f hf (decode A hcA beta D W W0 S st F p)=0:=by
 obtain ⟨a,ha⟩:=hF p
 unfold excessObservable
 apply Finset.sum_eq_zero
 intro c _hc
 by_cases hHigh:rootCap R j+2<2*D.genus c+D.boundaryCount c
 · rw [ite_eq_left hHigh]
   let c0:=a.vertexEquiv.symm c
   have he:a.vertexEquiv c0=c:=a.vertexEquiv.apply_symm_apply c
   have hz:=identified_component_excess_zero A hcA W0 S D W beta st hg p a (F p) c0 (ha c0)
    R hR j f hf (by simpa only [he] using hHigh)
   simpa only [he,decode] using hz
 · exact ite_eq_right hHigh

end WP.V5.ExcessTypes
