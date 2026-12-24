import Papers.WP.Proof.Local.TwoRootKernelUpper.Measurable

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.TwoCarrierExactWP
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.Stage1.CutBoundary WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.ActualSupportFunctor WP.V5.Stage1.JointMatching
open WP.V5.Stage1.PooledPair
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

include hF in
/-- The ACTUAL one-child WP root integral is Borel in the entire positive
physical vector, without an extra measurable-family hypothesis. -/
theorem measurable_actual_component_integral {n r:ℕ}(D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))(c:Fin D.components)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
    Measurable (fun x:PositiveLengths r=>componentWPIntegral W0 S0 D st R j
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal x c) := by
  let m:=Fintype.card (CarrierSide D c)
  let L:Fin m≃CarrierSide D c:=(Fintype.equivFin _).symm
  let V:PositiveLengths r→PositiveLengths m:=fun x=>
    ⟨fun i=>x.val (edgeOf D c L i),fun i=>x.property (edgeOf D c L i)⟩
  have hm:Measurable V:=by
    apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply (edgeOf D c L i)).comp measurable_subtype_coe
  have hI:=WP.V5.RootRegularity.measurable_sourceWPIntegral W0 S0 F hF
    (D.genus c) (cuspCount D c) m (stable_cusp_first D c L (st c)) R hR j hj (positiveTest f)
  have he:(fun x:PositiveLengths r=>componentWPIntegral W0 S0 D st R j
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal x c)=
    (fun x=>ENNReal.ofReal (sourceWPIntegral F (D.genus c) (cuspCount D c) m
      (stable_cusp_first D c L (st c)) (V x).val (V x).property R hR j hj (positiveTest f))):=by
    funext x
    exact actual_positive_component_source_integral W0 S0 F hF D st c L x R hR j hj f
  rw [he]
  exact (hI.comp hm).ennreal_ofReal

include hF in
/-- The ORIGINAL full child-product pair observable has a genuine Borel
WP integral in physical lengths. This permits equality, rather than only
superadditivity, when moving the actual finite catalogue through Tonelli. -/
theorem measurable_actual_pair_integral {n r:ℕ}(D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))(M:ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    Measurable (fun x:PositiveLengths r=>∫⁻Y:PieceTuple (G:=G) D x.val,
      OrderedPairCut.pairObservable W0 S0 D st M R S j k
        (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
        (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
        (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal ⟨x,Y⟩
      ∂pieceWP (G:=G) D x.val) := by
  simp_rw [actual_pairObservable_WP_product]
  apply Finset.measurable_sum
  intro rho _hrho
  by_cases he:WP.V5.Stage1.PairCutCover.Eligible D M rho
  · simp only [ite_eq_left he]
    exact ((Finset.measurable_prod _ (fun v _=>measurable_actual_component_mass D v (st v))).mul
      (measurable_actual_component_integral W0 S0 F hF D st (rho 0) R hR j hj f)).mul
      (measurable_actual_component_integral W0 S0 F hF D st (rho 1) S hS k hk q)
  · simp only [ite_eq_right he]
    exact measurable_const

end WP.V5.Stage1.TwoCarrierExactWP
