import Papers.WP.Proof.Local.TwoCarrierTypedChild.Objects
import Papers.WP.Proof.Local.TwoCarrierExactWP.ActualMeasurable

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedWP
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.Stage1.CutBoundary WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.ActualSupportFunctor WP.V5.Stage1.JointMatching
open WP.V5.Stage1.PooledPair
open WP.V5.Stage1.PairTypedChild WP.V5.Stage1.PairFixedTypes
open WP.V5.CutSupport
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PairSigned
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.JointPositiveKernel
open WP.V5.Stage1.PairKernelUpper WP.V5.Stage1.PairWPProduct WP.V5.Stage1.PositivePairSource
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

/-- Finite Tonelli for the SAME typed original two-child product. -/
theorem typed_integral_eq_condition_sum {n r:ℕ}(D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))(M k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (R S:ℝ)(j k:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
    (q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q)(x:PositiveLengths r):
    (∫⁻Y:PieceTuple (G:=G) D x.val,
      typedPairObservable W0 S0 D st M k1 k2 tg ta R S j k f hf q hq ⟨x,Y⟩
        ∂pieceWP (G:=G) D x.val)=
    ∑roots:Fin 2→Fin D.components,if Condition D M k1 k2 tg ta roots then
      (∫⁻Y:PieceTuple (G:=G) D x.val,
        componentFibre W0 S0 D st R j f hf (roots 0) ⟨x,Y⟩*
        componentFibre W0 S0 D st S k q hq (roots 1) ⟨x,Y⟩
          ∂pieceWP (G:=G) D x.val) else 0:=by
  have hm (c:Fin D.components)(R0:ℝ)(j0:ℕ)(f0:(Fin j0→PSL2)→ℝ≥0∞)(hf0:Measurable f0):
      Measurable (fun Y:PieceTuple (G:=G) D x.val=>
        componentFibre W0 S0 D st R0 j0 f0 hf0 c ⟨x,Y⟩):=
    (measurable_componentSliceFibre W0 S0 D st R0 j0 f0 hf0 x c).comp (measurable_pi_apply c)
  unfold typedPairObservable
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro roots _hr
    by_cases ht:Condition D M k1 k2 tg ta roots
    · simp only [ht,ite_true]
    · simp only [ht,ite_false,lintegral_zero]
  · intro roots _hr
    by_cases ht:Condition D M k1 k2 tg ta roots
    · simp only [ht,ite_true]
      exact (hm (roots 0) R j f hf).mul (hm (roots 1) S k q hq)
    · simp only [ht,ite_false]
      exact measurable_const

/-- Exact genuine coordinate extraction retains every complementary WP
mass and both actual root integrals. Loops/shared seams use one vector. -/
theorem typed_integral_eq_products {n r:ℕ}(D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))(M k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (R S:ℝ)(j k:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
    (q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q)(x:PositiveLengths r):
    (∫⁻Y:PieceTuple (G:=G) D x.val,
      typedPairObservable W0 S0 D st M k1 k2 tg ta R S j k f hf q hq ⟨x,Y⟩
        ∂pieceWP (G:=G) D x.val)=
    ∑roots:Fin 2→Fin D.components,if Condition D M k1 k2 tg ta roots then
      (∏v∈(Finset.univ.erase (roots 0)).erase (roots 1),
        G.wpMeasure (D.genus v) (D.boundaryCount v) (D.boundaryLengths x.val v) univ)*
      componentWPIntegral W0 S0 D st R j f hf x (roots 0)*
      componentWPIntegral W0 S0 D st S k q hq x (roots 1) else 0:=by
  rw [typed_integral_eq_condition_sum W0 S0]
  apply Finset.sum_congr rfl
  intro roots _hr
  by_cases ht:Condition D M k1 k2 tg ta roots
  · simp only [ht,ite_true]
    exact actual_two_component_WP_product W0 S0 D st R S j k f hf q hq x
      (roots 0) (roots 1) (fun hh=>(by decide:(0:Fin 2)≠1) (ht.2.1.1 hh))
  · simp only [ht,ite_false]

include hF in
/-- Actual typed root-product WP integration is Borel in the entire
common physical vector, supplied by the existing genuine root regularity. -/
theorem measurable_actual_typed_integral {n r:ℕ}(D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))(M k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    Measurable (fun x:PositiveLengths r=>∫⁻Y:PieceTuple (G:=G) D x.val,
      typedPairObservable W0 S0 D st M k1 k2 tg ta R S j k
        (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
        (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
        (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal ⟨x,Y⟩
          ∂pieceWP (G:=G) D x.val):=by
  simp_rw [typed_integral_eq_products W0 S0]
  apply Finset.measurable_sum
  intro roots _hr
  by_cases ht:Condition D M k1 k2 tg ta roots
  · simp only [ht,ite_true]
    exact ((Finset.measurable_prod _ (fun v _=>measurable_actual_component_mass D v (st v))).mul
      (TwoCarrierExactWP.measurable_actual_component_integral W0 S0 F hF D st (roots 0) R hR j hj f)).mul
      (TwoCarrierExactWP.measurable_actual_component_integral W0 S0 F hF D st (roots 1) S hS k hk q)
  · simp only [ht,ite_false]
    exact measurable_const

end WP.V5.Stage1.PairTypedWP
