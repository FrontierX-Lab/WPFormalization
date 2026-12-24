import Papers.WP.Proof.Local.TwoRootPositiveSource.Integral
import Papers.WP.Proof.Local.FullTwoCarrierSource.EmptyVectors

/-! Actual NONNEGATIVE two-root child-product dictionary in the single
joint nominal code, before the once-only original catalogue estimate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.FullPairSource
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.RawFibre WP.V5.SignedWP
open WP.V5.Local.CutSlot WP.V5.Stage1.CutBoundary
open WP.V5.CutSupport WP.V5.GenuineChildCut WP.V5.ActualSupportFunctor WP.V5.CutEdgeReindex
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PairSigned WP.V5.Stage1.PairWPProduct
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.FullJointMatching WP.V5.Stage1.PositivePairSource
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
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
/-- Actual nonnegative two-root WP product on the true empty-exterior cut.
No outside mass remains, and positive tests are the original positive parts. -/
theorem actual_empty_positive_source_product {n r k1 k2:ℕ}
    (D:MulticurveCutData n r)(st:∀v,WP.Stable (D.genus v) (D.boundaryCount v))
    (c d:Fin D.components)(p:WP.V5.SourceUnbox.FullSlotPattern (k1+k2))
    (hEmpty:p.blocks=∅)(M:EmptyMatching D c d p hEmpty)(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∫⁻Y:PieceTuple (G:=G) D x.val,
      componentFibre W0 S0 D st R j (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal c ⟨x,Y⟩*
      componentFibre W0 S0 D st S k (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
        (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal d ⟨x,Y⟩
      ∂pieceWP (G:=G) D x.val)=
      ENNReal.ofReal (sourceWPIntegral F (D.genus c) (cuspCount D c) k1
        (stable_cusp_first D c (emptyPhysicalFirst D c d p hEmpty M) (st c))
        (emptyFirstSourceLengths p hEmpty (positiveLengthEquiv M.2.1.symm x)).val
        (emptyFirstSourceLengths p hEmpty (positiveLengthEquiv M.2.1.symm x)).property R hR j hj (positiveTest f))*
      ENNReal.ofReal (sourceWPIntegral F (D.genus d) (cuspCount D d) k2
        (stable_cusp_first D d (emptyPhysicalSecond D c d p hEmpty M) (st d))
        (emptySecondSourceLengths p hEmpty (positiveLengthEquiv M.2.1.symm x)).val
        (emptySecondSourceLengths p hEmpty (positiveLengthEquiv M.2.1.symm x)).property S hS k hk (positiveTest q)):=by
  have hout:(Finset.univ.erase c).erase d=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvd,hv⟩:=Finset.mem_erase.mp hv
    obtain ⟨hvc,_⟩:=Finset.mem_erase.mp hv
    rcases emptyMatching_all_roots D c d p hEmpty M v with h|h
    · exact hvc h
    · exact hvd h
  have h:=actual_two_component_WP_product W0 S0 D st R S j k
    (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
    (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
    (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
    (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal x c d
    (empty_matching_roots_distinct D c d p hEmpty M)
  rw [actual_positive_component_source_integral W0 S0 F hF D st c
      (emptyPhysicalFirst D c d p hEmpty M) x R hR j hj f,
    actual_positive_component_source_integral W0 S0 F hF D st d
      (emptyPhysicalSecond D c d p hEmpty M) x S hS k hk q] at h
  simpa only [hout,Finset.prod_empty,one_mul,
    empty_first_source_vector p hEmpty D c d M x,
    empty_second_source_vector p hEmpty D c d M x] using h

end WP.V5.Stage1.FullPairSource
