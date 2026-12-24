import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.Integrated
import Papers.WP.Proof.Local.GlobalDisjointPairWP.SourceLabels

/-! Actual original catalogue bound at fixed two root-degrees. It uses
ONE true cut classification/index normalization, not a coarse orbit count. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.FullPairAdmissible
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair WP.V5.Stage1.JointPositiveKernel
open WP.V5.Stage1.FullJointMatching WP.V5.SourceUnbox
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  (F : FibreFamily G)
  (hF : ∀(g n : ℕ)(st : WP.Stable g n)(L : Fin n→ℝ)(hL : ∀i,0≤L i)
    (R : ℝ)(hR : 0≤R)(j : ℕ)(hj : 0<j)(f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

open WP.V5.CutEdgeReindex WP.V5.Stage1.GlobalPairWP
include hF in
/-- Actual unnormalized WP expected disjoint-pair sum equals the COMPLETE
allocation formula for every stable source (with the original MI exceptions).
The original edge 1/r!, two slot factorials, SINGLE length/twist Jacobian,
all genera and individual cusp labels are retained. -/
theorem original_disjoint_WP_eq_full_allocation (T:MulticurveTopology.{u,v,w,z} G H)
    (g n:ℕ)(hstable:WP.Stable g n)(h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    Measurable (originalDisjointPairSum (SB:=SB) A hcA hstable R S j k
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (fun a=>ENNReal.ofReal (extendWindowTest q.val a))) ∧
    (∫⁻X,originalDisjointPairSum (SB:=SB) A hcA hstable R S j k
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (fun a=>ENNReal.ofReal (extendWindowTest q.val a)) X ∂G.wpMeasure g n (fun _=>0))=
    ∑r∈Finset.range (2*(DisjointSourceWindow.pairRootCap R S j k+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      ∫⁻x:PositiveLengths r,
        fullAllocationSum F g n r (DisjointSourceWindow.pairRootCap R S j k) x R S hR hS j k hj hk f q*
          ∏i,ENNReal.ofReal (x.val i)
            ∂positiveLengthMeasure.restrict (physicalBox r (DisjointSourceWindow.pairCurveWindow R S j k)):=by
  have h:=original_disjoint_pair_wp_formula_source_labels A T hcA hstable W0 S0 h11 h20 R S hR hS j k
    (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
    (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
    (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
    (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal
  refine ⟨h.1,h.2.trans ?_⟩
  apply Finset.sum_congr rfl
  intro r _hr
  apply congrArg (fun z:ℝ≥0∞=>(r.factorial:ℝ≥0∞)⁻¹*z)
  simpa only [MulticurveTopology.coefficient,physicalBox] using
    actual_cut_catalogue_integrals_eq_full_kernels W0 S0 F hF T g n r
      (DisjointSourceWindow.pairRootCap R S j k) (DisjointSourceWindow.pairCurveWindow R S j k)
      R S hR hS j k hj hk f q

end WP.V5.Stage1.FullPairAdmissible
