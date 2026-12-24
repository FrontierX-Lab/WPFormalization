import Papers.WP.Proof.Local.TwoCarrierTypedWPExpansion.Integrated
import Papers.WP.Proof.Local.TwoCarrierTypedWPExpansion.Integration

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedWP
open WP.V5.CutEdgeReindex
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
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

include hF in
/-- Exact original physical fixed-type WP moment with the complete
joint allocation code. Actual source labels, both slot factorials,
edge inverse-factorial and ONE common Jacobian are retained. -/
theorem original_typed_WP_eq_allocation (T:MulticurveTopology.{u,v,w,z} G H)
    (g n:ℕ)(hstable:WP.Stable g n)
    (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
      (chosenSourceLift (A.model g n X).surface).group)
    (hLabels:SourceLabelsAgree A hcA beta W0 hstable)
    (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
    (k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    Measurable (originalTypedPairSum (SB:=SB) A hcA beta hstable k1 k2 tg ta R S j k
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (fun a=>ENNReal.ofReal (extendWindowTest q.val a))) ∧
    (∫⁻X,originalTypedPairSum (SB:=SB) A hcA beta hstable k1 k2 tg ta R S j k
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (fun a=>ENNReal.ofReal (extendWindowTest q.val a)) X ∂G.wpMeasure g n (fun _=>0))=
    ∑r∈Finset.range (2*(DisjointSourceWindow.pairRootCap R S j k+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      ∫⁻x:PositiveLengths r,typedAllocationSum F g n r (DisjointSourceWindow.pairRootCap R S j k)
        k1 k2 tg ta x R S hR hS j k hj hk f q*∏i,ENNReal.ofReal (x.val i)
          ∂positiveLengthMeasure.restrict (physicalBox r (DisjointSourceWindow.pairCurveWindow R S j k)):=by
  have h:=original_typed_pair_wp_formula A T hcA beta hstable W0 S0 k1 k2 tg ta hLabels h11 h20
    R S hR hS j k
    (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
    (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
    (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
    (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal
  refine ⟨h.1,h.2.trans ?_⟩
  apply Finset.sum_congr rfl
  intro r _hr
  apply congrArg (fun z:ℝ≥0∞=>(r.factorial:ℝ≥0∞)⁻¹*z)
  simpa only [MulticurveTopology.coefficient,physicalBox] using
    actual_typed_catalogue_integrals_eq_kernels W0 S0 F hF T g n r
      (DisjointSourceWindow.pairRootCap R S j k) k1 k2 tg ta
      (DisjointSourceWindow.pairCurveWindow R S j k) R S hR hS j k hj hk f q

end WP.V5.Stage1.PairTypedWP
