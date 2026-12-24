import Papers.WP.Proof.Local.FullTwoCarrierPhysical.Integral
import Papers.WP.Proof.Local.FullTwoCarrierPhysical.RankFold
import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.Global

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.FullPairPhysical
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

include hF in
/-- The actual outer physical integral and its complete original edge-rank
sum are exactly the single canonical-coordinate allocation formula. -/
theorem actual_outer_integrals_canonical (g n M:ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∑r∈Finset.range (2*(M+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      ∫⁻x:PositiveLengths r,fullAllocationSum F g n r M x R S hR hS j k hj hk f q*
        ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W))=
      canonicalAllocationIntegral F g n M W R S hR hS j k hj hk f q:=by
  calc
    _=∑r∈Finset.range (2*(M+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
        orderedAllocationIntegral F g n r M W R S hR hS j k hj hk f q:=by
      apply Finset.sum_congr rfl
      intro r _hr
      exact congrArg (fun z:ℝ≥0∞=>(r.factorial:ℝ≥0∞)⁻¹*z)
        (integral_full_allocation W0 S0 F hF g n r M W R S hR hS j k hj hk f q)
    _=_:=full_ordered_to_canonical F g n M W R S hR hS j k hj hk f q

open WP.V5.Stage1.GlobalPairWP
include hF in
/-- The SAME original physical disjoint-pair WP moment in one canonical
edge array per complete pattern. No large-genus or exterior assumption. -/
theorem original_disjoint_WP_eq_canonical (T:MulticurveTopology.{u,v,w,z} G H)
    (g n:ℕ)(hs:WP.Stable g n)(h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∫⁻X,originalDisjointPairSum (SB:=SB) A hcA hs R S j k
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (fun a=>ENNReal.ofReal (extendWindowTest q.val a)) X ∂G.wpMeasure g n (fun _=>0))=
      canonicalAllocationIntegral F g n (DisjointSourceWindow.pairRootCap R S j k)
        (DisjointSourceWindow.pairCurveWindow R S j k) R S hR hS j k hj hk f q:=by
  have h:=WP.V5.Stage1.FullPairAdmissible.original_disjoint_WP_eq_full_allocation W0 S0 F hF
    T g n hs h11 h20 R S hR hS j k hj hk f q
  exact h.2.trans (actual_outer_integrals_canonical W0 S0 F hF g n
    (DisjointSourceWindow.pairRootCap R S j k) (DisjointSourceWindow.pairCurveWindow R S j k)
    R S hR hS j k hj hk f q)

include hF in
/-- Original WP probability normalization is exactly ONE 1/V_{g,n}.
No positivity/finite expectation is inferred merely from this identity. -/
theorem original_disjoint_probability_eq_canonical (T:MulticurveTopology.{u,v,w,z} G H)
    (g n:ℕ)(hs:WP.Stable g n)(h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∫⁻X,originalDisjointPairSum (SB:=SB) A hcA hs R S j k
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (fun a=>ENNReal.ofReal (extendWindowTest q.val a)) X ∂wpProbability G g n)=
      (ENNReal.ofReal (cuspVolume G g n))⁻¹*
        canonicalAllocationIntegral F g n (DisjointSourceWindow.pairRootCap R S j k)
          (DisjointSourceWindow.pairCurveWindow R S j k) R S hR hS j k hj hk f q:=by
  have hm:G.wpMeasure g n (fun _=>0) univ=ENNReal.ofReal (cuspVolume G g n):=
    (ENNReal.ofReal_toReal (G.finite_volume g n (fun _=>0) hs (fun _=>le_rfl))).symm
  rw [wpProbability,lintegral_smul_measure,smul_eq_mul,hm,
    original_disjoint_WP_eq_canonical W0 S0 F hF T g n hs h11 h20 R S hR hS j k hj hk f q]

end WP.V5.Stage1.FullPairPhysical
