import Papers.WP.Proof.Local.FullTwoCarrierPhysical.Expressions
import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.Integrated

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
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

private theorem lintegral_double_sum {X:Type*}[MeasurableSpace X]
    (s t:Finset ℕ)(mu:Measure X)(c:ℕ→ℕ→ℝ≥0∞)(v:ℕ→ℕ→X→ℝ≥0∞)
    (hm:∀i j,Measurable (v i j)):
    (∫⁻x,∑i∈s,∑j∈t,c i j*v i j x ∂mu)=
      ∑i∈s,∑j∈t,c i j*(∫⁻x,v i j x ∂mu):=by
  rw [lintegral_finsetSum _ (fun i _=>Finset.measurable_sum _ (fun j _=>(hm i j).const_mul (c i j)))]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [lintegral_finsetSum _ (fun j _=>(hm i j).const_mul (c i j))]
  apply Finset.sum_congr rfl
  intro j _hj
  exact lintegral_const_mul _ (hm i j)

include hF in
/-- The complete original all-branch allocation integral has genuine
Tonelli equality, not superadditivity, before the edge-rank cancellation. -/
theorem integral_full_allocation (g n r M:ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∫⁻x:PositiveLengths r,fullAllocationSum F g n r M x R S hR hS j k hj hk f q*
      ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W))=
      orderedAllocationIntegral F g n r M W R S hR hS j k hj hk f q:=by
  let O:ℕ→ℕ→PositiveLengths r→ℝ≥0∞:=fun k1 k2 x=>
    ∑'p:SlotPattern (k1+k2),
      ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
        ∑'e:Fin r≃Fin (Fintype.card p.Edge),
          WP.V5.Stage1.JointPositiveKernel.admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q
  let E:ℕ→ℕ→PositiveLengths r→ℝ≥0∞:=fun k1 k2 x=>
    ∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
      ∑'e:Fin r≃Fin (Fintype.card (EmptyPair p.val)),
        emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs e g M x R S hR hS j k hj hk f q
  let J:PositiveLengths r→ℝ≥0∞:=fun x=>∏i,ENNReal.ofReal (x.val i)
  have hJ:Measurable J:=Finset.measurable_prod _
    (fun i _=>((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal)
  have hmO (k1 k2:ℕ):Measurable (O k1 k2):=
    Measurable.tsum (fun p=>Measurable.tsum (fun a=>Measurable.tsum (fun e=>
      WP.V5.Stage1.PairKernelUpper.measurable_admissible_positive_kernel W0 S0 F hF g M p a e
        R S hR hS j k hj hk f q)))
  have hmE (k1 k2:ℕ):Measurable (E k1 k2):=
    Measurable.tsum (fun p=>Measurable.tsum (fun h0=>Measurable.tsum (fun h1=>
      Measurable.tsum (fun cs=>Measurable.tsum (fun e=>measurable_empty_admissible_kernel
        W0 S0 F hF p.val p.property h0 h1 cs e g M R S hR hS j k hj hk f q)))))
  change (∫⁻x:PositiveLengths r,
    (∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),
      ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*(O k1 k2 x+E k1 k2 x))*J x
      ∂positiveLengthMeasure.restrict (physicalBox r W))=_
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [lintegral_double_sum (Finset.range (M+3)) (Finset.range (M+3))
    (positiveLengthMeasure.restrict (physicalBox r W))
    (fun k1 k2=>((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹)
    (fun k1 k2 x=>(O k1 k2 x+E k1 k2 x)*J x)
    (fun k1 k2=>((hmO k1 k2).add (hmE k1 k2)).mul hJ)]
  unfold orderedAllocationIntegral
  apply Finset.sum_congr rfl
  intro k1 _hk1
  apply Finset.sum_congr rfl
  intro k2 _hk2
  apply congrArg (fun z:ℝ≥0∞=>((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*z)
  calc
    _=(∫⁻x:PositiveLengths r,O k1 k2 x*J x ∂positiveLengthMeasure.restrict (physicalBox r W))+
       (∫⁻x:PositiveLengths r,E k1 k2 x*J x ∂positiveLengthMeasure.restrict (physicalBox r W)):=by
      simp_rw [add_mul]
      exact lintegral_add_left ((hmO k1 k2).mul hJ) _
    _=_:=congrArg₂ (fun a b:ℝ≥0∞=>a+b)
      (WP.V5.Stage1.PairKernelUpper.integral_joint_kernel_sum W0 S0 F hF g M
        (n:=n) (r:=r) (k1:=k1) (k2:=k2) W R S hR hS j k hj hk f q)
      (integral_empty_kernel_sum W0 S0 F hF g M
        (n:=n) (r:=r) (k1:=k1) (k2:=k2) W R S hR hS j k hj hk f q)

end WP.V5.Stage1.FullPairPhysical
