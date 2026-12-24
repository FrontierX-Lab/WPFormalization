import Papers.WP.Proof.Local.TwoCarrierTypedPhysicalEdges.Measurable

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedEdges
open WP.V5.Stage1.JointPositiveKernel
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Stage1.PairFixedTypes WP.V5.Stage1.PairHistogram WP.V5.Stage1.PairKernelUpper
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceUnbox WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.TwoRootSkeleton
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
/-- Genuine Tonelli for the original TWO-root independent kernel. Every
physical variable and its single twist Jacobian are unchanged; actual
source Borel regularity is proved upstream rather than assumed here. -/
theorem integral_typed_exterior_kernel_sum (g M : ℕ) {n r k1 k2 : ℕ} (tg ta:Fin 2→ℕ)
    (W : ℝ) (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∫⁻x : PositiveLengths r,
      (∑'p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ) ×
          (Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑'e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
            (if Matches ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p) tg ta then
              admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q else 0))*
              ∏i,ENNReal.ofReal (x.val i)
                ∂positiveLengthMeasure.restrict (physicalBox r W))=
      ∑'p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ) ×
          (Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑'e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
            ∫⁻x : PositiveLengths r,
              (if Matches ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p) tg ta then
              admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q else 0)*
                ∏i,ENNReal.ofReal (x.val i)
                  ∂positiveLengthMeasure.restrict (physicalBox r W):=by
  have hJ : Measurable (fun x : PositiveLengths r=>∏i,ENNReal.ofReal (x.val i)):=
    Finset.measurable_prod _ (fun i _=>((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal)
  have hm (p : SlotPattern (k1+k2))
      (a : (Fin (Fintype.card (Vertex p)+1)→ℕ) × (Fin n→Fin (Fintype.card (Vertex p)+1)))
      (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) :
      Measurable (fun x : PositiveLengths r=>
        (if Matches ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p) tg ta then
              admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q else 0)*
          ∏i,ENNReal.ofReal (x.val i)):=
    (measurable_typed_exterior_kernel W0 S0 F hF g M p a e tg ta R S hR hS j k hj hk f q).mul hJ
  simp_rw [←ENNReal.tsum_mul_right]
  rw [lintegral_tsum (fun p=>(Measurable.tsum
    (fun a=>Measurable.tsum (fun e=>hm p a e))).aemeasurable)]
  apply tsum_congr
  intro p
  rw [lintegral_tsum (fun a=>(Measurable.tsum (fun e=>hm p a e)).aemeasurable)]
  apply tsum_congr
  intro a
  exact lintegral_tsum (fun e=>(hm p a e).aemeasurable)

include hF in
/-- Genuine Tonelli for every no-exterior pattern and ALL its original
genus/cusp/edge labels, with the original physical measure and ONE Jacobian. -/
theorem integral_typed_empty_kernel_sum (g M:ℕ){n r k1 k2:ℕ}(tg ta:Fin 2→ℕ)
    (W R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∫⁻x:PositiveLengths r,
      (∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
        ∑'e:Fin r≃Fin (Fintype.card (EmptyPair p.val)),
          (if Matches (@emptyNominalCut n r k1 k2 p.val p.property e h0 h1 cs) (fun i:Fin 2=>i) tg ta then
          emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs e g M x R S hR hS j k hj hk f q else 0))*
            ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W))=
    ∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
      ∑'e:Fin r≃Fin (Fintype.card (EmptyPair p.val)),
        ∫⁻x:PositiveLengths r,
          (if Matches (@emptyNominalCut n r k1 k2 p.val p.property e h0 h1 cs) (fun i:Fin 2=>i) tg ta then
          emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs e g M x R S hR hS j k hj hk f q else 0)*
            ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W):=by
  have hJ:Measurable (fun x:PositiveLengths r=>∏i,ENNReal.ofReal (x.val i)):=
    Finset.measurable_prod _ (fun i _=>((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal)
  have hm (p:EmptyPatternIndex (k1+k2))(h0 h1:ℕ)(cs:Fin n→Fin 2)
      (e:Fin r≃Fin (Fintype.card (EmptyPair p.val))):
      Measurable (fun x:PositiveLengths r=>(if Matches (@emptyNominalCut n r k1 k2 p.val p.property e h0 h1 cs) (fun i:Fin 2=>i) tg ta then
          emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs e g M x R S hR hS j k hj hk f q else 0)*∏i,ENNReal.ofReal (x.val i)):=
    (measurable_typed_empty_kernel W0 S0 F hF p.val p.property h0 h1 cs e tg ta g M R S hR hS j k hj hk f q).mul hJ
  simp_rw [←ENNReal.tsum_mul_right]
  rw [lintegral_tsum (fun p=>(Measurable.tsum (fun h0=>Measurable.tsum (fun h1=>
    Measurable.tsum (fun cs=>Measurable.tsum (fun e=>hm p h0 h1 cs e))))).aemeasurable)]
  apply tsum_congr
  intro p
  rw [lintegral_tsum (fun h0=>(Measurable.tsum (fun h1=>Measurable.tsum
    (fun cs=>Measurable.tsum (fun e=>hm p h0 h1 cs e)))).aemeasurable)]
  apply tsum_congr
  intro h0
  rw [lintegral_tsum (fun h1=>(Measurable.tsum (fun cs=>Measurable.tsum
    (fun e=>hm p h0 h1 cs e))).aemeasurable)]
  apply tsum_congr
  intro h1
  rw [lintegral_tsum (fun cs=>(Measurable.tsum (fun e=>hm p h0 h1 cs e)).aemeasurable)]
  apply tsum_congr
  intro cs
  exact lintegral_tsum (fun e=>(hm p h0 h1 cs e).aemeasurable)

end WP.V5.Stage1.PairTypedEdges
