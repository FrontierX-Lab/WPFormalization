import Papers.WP.Proof.Local.TwoRootSourceWeights.Source
import Papers.WP.Proof.Local.FullTwoCarrierSource.EmptySignedProduct
import Papers.WP.Proof.Local.FullTwoCarrierSource.EmptyPositiveProduct
import Papers.WP.Proof.Local.FullTwoCarrierSource.EmptyCusps
import Papers.WP.Proof.Local.FullTwoCarrierSource.EmptyKernels

/-! Discharge the actual constant-on-complete-matching weight condition:
the original pieceWP product equals the independent joint allocation kernel. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.FullPairSource
open WP.Critical WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.Stage1.CutBoundary WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.ActualSupportFunctor WP.V5.Stage1.JointMatching
open WP.V5.CutSupport
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PairSigned
open WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.TwoRootContraction WP.V5.Stage1.FullJointMatching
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

variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)
    (st:∀v,WP.Stable (D.genus v) (D.boundaryCount v))(c d:Fin D.components)
    (p:WP.V5.SourceUnbox.FullSlotPattern (k1+k2))(hEmpty:p.blocks=∅)
    (M:EmptyMatching D c d p hEmpty)(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k)

include hF in
/-- The TRUE actual WP product equals the b=0 independent kernel. Each
root's cusp histogram is proved from the original labelled cusp transport;
no matching/measure/kernel equality is assumed as a field. -/
theorem actual_empty_positive_eq_kernel:
    (∫⁻Y:PieceTuple (G:=G) D x.val,
      componentFibre W0 S0 D st R j (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal c ⟨x,Y⟩*
      componentFibre W0 S0 D st S k (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
        (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal d ⟨x,Y⟩
      ∂pieceWP (G:=G) D x.val)=
      emptyPositiveKernel F p hEmpty (D.genus c) (D.genus d)
        (cutCuspHistogram M.1 (0:Fin 2)) (cutCuspHistogram M.1 (1:Fin 2))
        (positiveLengthEquiv M.2.1.symm x) R S hR hS j k hj hk f q := by
  have hst:WP.Stable (D.genus c) (cuspCount D c+k1) ∧ WP.Stable (D.genus d) (cuspCount D d+k2):=
    ⟨stable_cusp_first D c (emptyPhysicalFirst D c d p hEmpty M) (st c),
      stable_cusp_first D d (emptyPhysicalSecond D c d p hEmpty M) (st d)⟩
  simpa only [empty_first_cusp_histogram D c d p hEmpty M,
    empty_second_cusp_histogram D c d p hEmpty M,emptyPositiveKernel,dite_eq_left hst] using
    actual_empty_positive_source_product W0 S0 F hF D st c d p hEmpty M x R S hR hS j k hj hk f q

include hF in
/-- Signed tests have the same literal independent two-genus/two-cusp
kernel, on exactly the SAME whole actual product measure. -/
theorem actual_empty_signed_eq_kernel:
    Integrable (fun Y:PieceTuple (G:=G) D x.val=>
      signedCoordinate W0 S0 D st R j f.val x c (Y c)*
        signedCoordinate W0 S0 D st S k q.val x d (Y d)) (pieceWP (G:=G) D x.val) ∧
    (∫Y:PieceTuple (G:=G) D x.val,
      signedCoordinate W0 S0 D st R j f.val x c (Y c)*
        signedCoordinate W0 S0 D st S k q.val x d (Y d) ∂pieceWP (G:=G) D x.val)=
      emptySignedKernel F p hEmpty (D.genus c) (D.genus d)
        (cutCuspHistogram M.1 (0:Fin 2)) (cutCuspHistogram M.1 (1:Fin 2))
        (positiveLengthEquiv M.2.1.symm x) R S hR hS j k hj hk f q := by
  have hst:WP.Stable (D.genus c) (cuspCount D c+k1) ∧ WP.Stable (D.genus d) (cuspCount D d+k2):=
    ⟨stable_cusp_first D c (emptyPhysicalFirst D c d p hEmpty M) (st c),
      stable_cusp_first D d (emptyPhysicalSecond D c d p hEmpty M) (st d)⟩
  have h:=actual_empty_matching_source_product W0 S0 F hF D st c d p hEmpty M x R S hR hS j k hj hk f q
  refine ⟨h.1,?_⟩
  simpa only [empty_first_cusp_histogram D c d p hEmpty M,
    empty_second_cusp_histogram D c d p hEmpty M,emptySignedKernel,dite_eq_left hst] using h.2

end WP.V5.Stage1.FullPairSource
