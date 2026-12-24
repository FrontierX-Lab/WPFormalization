import Papers.WP.Proof.Local.TwoCarrierSignedSpatial.Expectation
import Papers.WP.Proof.Local.TwoCarrierWholePrinted.Source
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairSigned
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceUnbox WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.FullJointMatching WP.V5.Stage1.FullPairAdmissible WP.V5.CutEdgeReindex
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hcA:CompleteAmbient A}
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(S0:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
   F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
     signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
       R j (extendWindowTest f.val))






open WP.V5.Stage1 WP.V5.Stage1.GlobalPairWP WP.V5.Stage1.PairWhole

/-- Ordinary negation on the SAME bounded Borel window test space. -/
def negWindowTest {R:ℝ}{j:ℕ}(f:BorelWindowTest R j):BorelWindowTest R j:=by
  refine ⟨fun a=>-f.val a,f.property.1.neg,?_⟩
  obtain ⟨C,hC,hb⟩:=f.property.2
  exact ⟨C,hC,fun a=>by simpa only [abs_neg] using hb a⟩

theorem extend_negWindowTest {R:ℝ}{j:ℕ}(f:BorelWindowTest R j):
    extendWindowTest (negWindowTest f).val=fun a=>-extendWindowTest f.val a:=by
  funext a
  unfold extendWindowTest
  split_ifs
  · rfl
  · exact neg_zero.symm

/-- The explicit signed POLARIZATION of the actual whole-orthant NN
formula. This definition does not pretend the four terms have already
been combined into a single signed I_f*I_q integrand. -/
def polarizedWholePairMoment (g n M:ℕ)(R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ:=
  ((ENNReal.ofReal (cuspVolume G g n))⁻¹*
    wholePrintedAllocationIntegral F g n M R S hR hS j k hj hk f q).toReal-
  ((ENNReal.ofReal (cuspVolume G g n))⁻¹*
    wholePrintedAllocationIntegral F g n M R S hR hS j k hj hk f (negWindowTest q)).toReal-
  ((ENNReal.ofReal (cuspVolume G g n))⁻¹*
    wholePrintedAllocationIntegral F g n M R S hR hS j k hj hk (negWindowTest f) q).toReal+
  ((ENNReal.ofReal (cuspVolume G g n))⁻¹*
    wholePrintedAllocationIntegral F g n M R S hR hS j k hj hk (negWindowTest f) (negWindowTest q)).toReal

include hF in
/-- Actual signed physical pair WP expectation equals the four finite
full-positive-orthant printed terms, using the SAME F for all four tests. -/
theorem original_signed_probability_eq_polarized
    (T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(hs:WP.Stable g n)
    (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    Integrable (originalSignedDisjointPairSum (SB:=SB) A hcA hs R S j k
      (extendWindowTest f.val) (extendWindowTest q.val)) (wpProbability G g n) ∧
    (∫X,originalSignedDisjointPairSum (SB:=SB) A hcA hs R S j k
      (extendWindowTest f.val) (extendWindowTest q.val) X ∂wpProbability G g n)=
      polarizedWholePairMoment F g n (DisjointSourceWindow.pairRootCap R S j k)
        R S hR hS j k hj hk f q:=by
  have he:=original_signed_pair_expectation_parts W0 S0 T g n hs h11 h20 R S hR hS j k hj hk f q
  have h00:=original_probability_eq_printed_whole W0 S0 F hF T g n hs h11 h20 R S hR hS j k hj hk f q
  have h01:=original_probability_eq_printed_whole W0 S0 F hF T g n hs h11 h20 R S hR hS j k hj hk f (negWindowTest q)
  have h10:=original_probability_eq_printed_whole W0 S0 F hF T g n hs h11 h20 R S hR hS j k hj hk (negWindowTest f) q
  have h11p:=original_probability_eq_printed_whole W0 S0 F hF T g n hs h11 h20 R S hR hS j k hj hk
    (negWindowTest f) (negWindowTest q)
  simp only [extend_negWindowTest] at h01 h10 h11p
  refine ⟨he.1,he.2.trans ?_⟩
  rw [h00,h01,h10,h11p]
  rfl

end WP.V5.Stage1.PairSigned
