import Papers.WP.Proof.Local.TwoCarrierCoupledRootBudget.ActualProduct
import Papers.WP.Proof.Local.TwoCarrierCoupledRootBudget.Exhaustion
import Papers.WP.Proof.Local.DisjointSourceWindow.Shortness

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

theorem high_right_actual_pair_integral_ae_zero (hg:WP.Stable g n)
    (hLabels:SourceLabelsAgree A hcA beta W0 hg)
    (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
    (hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑c,D.genus c)+r+1=g+D.components)
    (R S:ℝ)(hS:0≤S)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
    (q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q)
    (c d:Fin D.components)(hHigh:rootCap S k+2<2*D.genus d+D.boundaryCount d):
    ∀ᵐx:PositiveLengths r ∂positiveLengthMeasure.restrict {x|∀e,x.val e≤W},
      (∫⁻Y:PieceTuple (G:=G) D x.val,
        componentFibre W0 S0 D st R j f hf c ⟨x,Y⟩*
        componentFibre W0 S0 D st S k q hq d ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val)=0:=by
  simpa only [mul_comm] using
    high_left_actual_pair_integral_ae_zero A hcA W0 S0 D W beta st hg hLabels h11 h20
      hConnected hEuler S R hS k j q hq f hf d c hHigh

/-- The two source root caps can be removed inside the ACTUAL same-cut
pair WP integral on its common box. No wanted vanishing, positive other
volume or independent-root null-set premise is supplied. -/
theorem actual_pair_budget_guard_ae_box (hg:WP.Stable g n)
    (hLabels:SourceLabelsAgree A hcA beta W0 hg)
    (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
    (hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑c,D.genus c)+r+1=g+D.components)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
    (q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q)(roots:Fin 2→Fin D.components):
    let K:=fun x:PositiveLengths r=>∫⁻Y:PieceTuple (G:=G) D x.val,
      componentFibre W0 S0 D st R j f hf (roots 0) ⟨x,Y⟩*
      componentFibre W0 S0 D st S k q hq (roots 1) ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val
    ∀ᵐx:PositiveLengths r ∂positiveLengthMeasure.restrict {x|∀e,x.val e≤W},
      K x=if (∀i:Fin 2,2*D.genus (roots i)+D.boundaryCount (roots i)≤
        WP.V5.Stage1.DisjointSourceWindow.pairRootCap R S j k+2) then K x else 0:=by
  dsimp only
  by_cases hc:∀i:Fin 2,2*D.genus (roots i)+D.boundaryCount (roots i)≤
      WP.V5.Stage1.DisjointSourceWindow.pairRootCap R S j k+2
  · exact Filter.Eventually.of_forall (fun _x=>(ite_eq_left hc).symm)
  · simp only [ite_eq_right hc]
    obtain ⟨i,hi⟩:=not_forall.mp hc
    fin_cases i
    · have hHi:rootCap R j+2<2*D.genus (roots 0)+D.boundaryCount (roots 0):=by
        have hm:=le_max_left (rootCap R j) (rootCap S k)
        have hi0:¬2*D.genus (roots 0)+D.boundaryCount (roots 0)≤
            WP.V5.Stage1.DisjointSourceWindow.pairRootCap R S j k+2:=hi
        simp only [WP.V5.Stage1.DisjointSourceWindow.pairRootCap] at hi0
        omega
      exact high_left_actual_pair_integral_ae_zero A hcA W0 S0 D W beta st hg hLabels h11 h20
        hConnected hEuler R S hR j k f hf q hq (roots 0) (roots 1) hHi
    · have hHi:rootCap S k+2<2*D.genus (roots 1)+D.boundaryCount (roots 1):=by
        have hm:=le_max_right (rootCap R j) (rootCap S k)
        have hi1:¬2*D.genus (roots 1)+D.boundaryCount (roots 1)≤
            WP.V5.Stage1.DisjointSourceWindow.pairRootCap R S j k+2:=hi
        simp only [WP.V5.Stage1.DisjointSourceWindow.pairRootCap] at hi1
        omega
      exact high_right_actual_pair_integral_ae_zero A hcA W0 S0 D W beta st hg hLabels h11 h20
        hConnected hEuler R S hS j k f hf q hq (roots 0) (roots 1) hHi

/-- Exact guard removal on the WHOLE original common edge measure by
countable exhaustion of that same space; rank zero is included. -/
theorem actual_pair_budget_guard_ae_whole (hg:WP.Stable g n)
    (hLabels:SourceLabelsAgree A hcA beta W0 hg)
    (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
    (hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑c,D.genus c)+r+1=g+D.components)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
    (q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q)(roots:Fin 2→Fin D.components):
    let K:=fun x:PositiveLengths r=>∫⁻Y:PieceTuple (G:=G) D x.val,
      componentFibre W0 S0 D st R j f hf (roots 0) ⟨x,Y⟩*
      componentFibre W0 S0 D st S k q hq (roots 1) ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val
    ∀ᵐx:PositiveLengths r ∂positiveLengthMeasure,
      K x=if (∀i:Fin 2,2*D.genus (roots i)+D.boundaryCount (roots i)≤
        WP.V5.Stage1.DisjointSourceWindow.pairRootCap R S j k+2) then K x else 0:=by
  dsimp only
  by_cases hc:∀i:Fin 2,2*D.genus (roots i)+D.boundaryCount (roots i)≤
      WP.V5.Stage1.DisjointSourceWindow.pairRootCap R S j k+2
  · exact Filter.Eventually.of_forall (fun _x=>(ite_eq_left hc).symm)
  · simp only [ite_eq_right hc]
    apply ae_zero_of_all_physical_boxes
    intro N
    simpa only [WP.V5.CutEdgeReindex.physicalBox,ite_eq_right hc] using
      actual_pair_budget_guard_ae_box A hcA W0 S0 D (N:ℝ) beta st hg hLabels h11 h20
        hConnected hEuler R S hR hS j k f hf q hq roots

end WP.V5.Stage1.PairRootBudget
