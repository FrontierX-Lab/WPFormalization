import Papers.WP.Proof.Local.SourceExcessTypeVanishing.Marginal
import Papers.WP.Proof.Local.TwoRootWPProduct.Coordinate

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.Stage1.PairRootBudget
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.ActualSupportFunctor WP.V5.NativeRootBudget
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutComponentFamily WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(S0:ClassicalBorderedSlices W0)
 {g n r:ℕ}(D:MulticurveCutData n r)(W:ℝ)
 (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
  (chosenSourceLift (A.model g n X).surface).group)
 (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))

/-- A high actual root forces its two-root child-WP product to vanish
on the SAME common physical edge measure. This does not extract a one-root
Lebesgue null set and pull it back through a possibly repeated edge map. -/
theorem high_left_actual_pair_integral_ae_zero (hg:WP.Stable g n)
    (hLabels:SourceLabelsAgree A hcA beta W0 hg)
    (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
    (hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑c,D.genus c)+r+1=g+D.components)
    (R S:ℝ)(hR:0≤R)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
    (q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q)
    (c d:Fin D.components)(hHigh:rootCap R j+2<2*D.genus c+D.boundaryCount c):
    ∀ᵐx:PositiveLengths r ∂positiveLengthMeasure.restrict {x|∀e,x.val e≤W},
      (∫⁻Y:PieceTuple (G:=G) D x.val,
        componentFibre W0 S0 D st R j f hf c ⟨x,Y⟩*
        componentFibre W0 S0 D st S k q hq d ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val)=0:=by
  have hm:=WP.V5.ExcessTypes.excess_component_piece_ae_zero A hcA W0 S0 D W beta st hg hLabels
    h11 h20 hConnected hEuler R hR j f hf c hHigh
  filter_upwards [hm] with x hx
  have hmeas:Measurable (fun Y:PieceTuple (G:=G) D x.val=>componentFibre W0 S0 D st R j f hf c ⟨x,Y⟩):=
    (PairWPProduct.measurable_componentSliceFibre W0 S0 D st R j f hf x c).comp (measurable_pi_apply c)
  have hzero:∀ᵐY:PieceTuple (G:=G) D x.val ∂pieceWP (G:=G) D x.val,
      componentFibre W0 S0 D st R j f hf c ⟨x,Y⟩=0:=(lintegral_eq_zero_iff hmeas).mp hx
  calc
    _=∫⁻_Y:PieceTuple (G:=G) D x.val,(0:ℝ≥0∞) ∂pieceWP (G:=G) D x.val:=by
      apply lintegral_congr_ae
      filter_upwards [hzero] with Y hY
      rw [hY,zero_mul]
    _=0:=lintegral_zero

end WP.V5.Stage1.PairRootBudget
