import Papers.WP.Proof.Local.SourceRootLengthSupport.Observable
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
namespace WP.V5.RootLength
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

local instance lengthPointLiftDiscrete (X:G.Moduli g n (fun _=>0)):
 DiscreteTopology (chosenSourceLift (A.model g n X).surface).group:=
 source_lift_discrete (A.model g n X).surface (chosenSourceLift (A.model g n X).surface)
local instance lengthPointLiftFree (X:G.Moduli g n (fun _=>0)):
 IsCancelSMul (chosenSourceLift (A.model g n X).surface).group ℍ:=
 source_lift_free (A.model g n X).surface (chosenSourceLift (A.model g n X).surface)


/-- The original identified actual star child vanishes on a bad physical
length vector. The actual root and whole isomorphism are retained. -/
theorem identified_star_length_zero (hg:WP.Stable g n)
 (p:ActualPoint A hcA beta D W)
 (a:(actualDescriptor A hcA beta D W p).Isomorphism D)
 (F:PieceTuple (G:=G) D (actualLengths A hcA beta D W p).val)
 (c:Fin (actualDescriptor A hcA beta D W p).components)
 (hIdent:ReindexedPieceIdentification A hcA beta D W W0 S st p a c (F (a.vertexEquiv c)))
 (hstar:∀e,∃b:Fin 2,D.edgeVertex (e,b)=a.vertexEquiv c)
 (R:ℝ)(hR:0≤R)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
 (hbad:∃e,4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)<(actualLengths A hcA beta D W p).val e):
 componentFibre W0 S D st R j f hf (a.vertexEquiv c)
  ⟨actualLengths A hcA beta D W p,F⟩=0:=by
 refine (componentFibre_eq_actual_component A hcA W0 S D W beta st hg p a F c hIdent R j f hf).trans ?_
 have hs:=all_edges_incident_transport a.symm (a.vertexEquiv c) hstar
 have hs':∀e,∃b:Fin 2,(actualDescriptor A hcA beta D W p).edgeVertex (e,b)=c:=by
  simpa only [MulticurveCutData.Isomorphism.symm,Equiv.symm_apply_apply] using hs
 exact actual_star_long_edge_zero (A.model g n p.1) (hcA g n p.1)
  (SB.regularity g n hg p.1) (chosenSourceLift (A.model g n p.1).surface)
  (beta p.1) p.2.val c hs' R hR j f hf hbad

/-- ALL legitimate roots are used, so root permutations and loop-side flips
are retained before the unrooted full-stabilizer cutting law. -/
theorem identified_badLengthObservable_zero (hg:WP.Stable g n)
 (F:∀p:ActualPoint A hcA beta D W,PieceTuple (G:=G) D (actualLengths A hcA beta D W p).val)
 (hF:PointwiseReindexedFamily A hcA beta D W W0 S st F)
 (M:ℕ)(R:ℝ)(hR:0≤R)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
 (p:ActualPoint A hcA beta D W):
 badLengthObservable W0 S D st M R j f hf (decode A hcA beta D W W0 S st F p)=0:=by
 obtain ⟨a,ha⟩:=hF p
 unfold badLengthObservable
 split_ifs with hb
 · unfold carrierObservable
   apply Finset.sum_eq_zero
   intro c _hc
   split_ifs with hr
   · let c0:=a.vertexEquiv.symm c
     have he:a.vertexEquiv c0=c:=a.vertexEquiv.apply_symm_apply c
     have hs:∀e,∃b:Fin 2,D.edgeVertex (e,b)=a.vertexEquiv c0:=by
      simpa only [he] using hr.1
     have hz:=identified_star_length_zero A hcA W0 S D W beta st hg p a (F p) c0 (ha c0)
      hs R hR j f hf hb
     simpa only [he,decode] using hz
   · rfl
 · rfl

end WP.V5.RootLength
