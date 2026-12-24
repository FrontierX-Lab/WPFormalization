import Papers.WP.Proof.Local.FullTwoCarrierPhysical.EmptyRanks
import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Joint

/-! Actual original catalogue bound at fixed two root-degrees. It uses
ONE true cut classification/index normalization, not a coarse orbit count. -/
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
open WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair WP.V5.Stage1.JointPositiveKernel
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

open WP.V5.Stage1.FullJointMatching WP.V5.Stage1.FullPairAdmissible WP.V5.Stage1.FullPairSource
open WP.V5.SourceUnbox WP.V5.CutEdgeReindex WP.V5.Stage1.PositivePairSource

/-- Both actual no-exterior source vectors are Borel functions of ONE
physical vector; shared seam coordinates are retained literally. -/
theorem measurable_empty_source_vectors {r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(he:p.blocks=∅)
    (e:Fin r≃Fin (Fintype.card (EmptyPair p))):
    Measurable (fun x:PositiveLengths r=>emptyFirstSourceLengths p he (positiveLengthEquiv e.symm x)) ∧
    Measurable (fun x:PositiveLengths r=>emptySecondSourceLengths p he (positiveLengthEquiv e.symm x)):=by
  constructor
  · apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro i
    change Measurable (fun x:PositiveLengths r=>x.val _)
    exact (measurable_pi_apply _).comp measurable_subtype_coe
  · apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro i
    change Measurable (fun x:PositiveLengths r=>x.val _)
    exact (measurable_pi_apply _).comp measurable_subtype_coe

include hF in
/-- Actual same-F source regularity supplies the b=0 kernel's Borel
property. No measurable-kernel or desired-integrability premise is added. -/
theorem measurable_empty_admissible_kernel {n r k1 k2:ℕ}
    (p:FullSlotPattern (k1+k2))(he:p.blocks=∅)
    (h0 h1:ℕ)(cs:Fin n→Fin 2)(e:Fin r≃Fin (Fintype.card (EmptyPair p)))
    (g M:ℕ)(R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    Measurable (fun x:PositiveLengths r=>emptyAdmissiblePositiveKernel F p he h0 h1 cs e g M x
      R S hR hS j k hj hk f q):=by
  unfold emptyAdmissiblePositiveKernel
  dsimp only
  split_ifs
  · by_cases st:WP.Stable h0 (WP.Critical.cutCuspHistogram cs 0+k1) ∧
        WP.Stable h1 (WP.Critical.cutCuspHistogram cs 1+k2)
    · have hm:=measurable_empty_source_vectors p he e
      have hm0:=WP.V5.RootRegularity.measurable_sourceWPIntegral W0 S0 F hF
        h0 (WP.Critical.cutCuspHistogram cs 0) k1 st.1 R hR j hj (positiveTest f)
      have hm1:=WP.V5.RootRegularity.measurable_sourceWPIntegral W0 S0 F hF
        h1 (WP.Critical.cutCuspHistogram cs 1) k2 st.2 S hS k hk (positiveTest q)
      simp only [emptyPositiveKernel,dite_eq_left st]
      exact ((hm0.comp hm.1).ennreal_ofReal).mul ((hm1.comp hm.2).ennreal_ofReal)
    · simp only [emptyPositiveKernel,dite_eq_right st]
      exact measurable_const
  · exact measurable_const

end WP.V5.Stage1.FullPairPhysical
