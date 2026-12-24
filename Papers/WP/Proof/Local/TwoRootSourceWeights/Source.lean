import Papers.WP.Proof.Local.TwoRootSourceWeights.Cusps
import Papers.WP.Proof.Local.TwoRootSignedProduct.Source

/-! The actual same-cut two-root WP product has the TWO literal joint
source slot vectors, retaining one physical edge array and every cusp label. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairSourceWeight
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.RawFibre WP.V5.SignedWP
open WP.V5.Local.CutSlot WP.V5.Stage1.CutBoundary
open WP.V5.CutSupport WP.V5.GenuineChildCut WP.V5.ActualSupportFunctor WP.V5.CutEdgeReindex
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PairSigned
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
/-- Exact ACTUAL original product integration after genuine joint matching.
The existing actual family identity is the only family parameter; no WP
product/count/asymptotic result is assumed. The original pieces/measure stay
unchanged, and BOTH source root vectors use the SAME physical reindexing. -/
theorem actual_joint_matching_source_product {n r k1 k2 : ℕ} (D : MulticurveCutData n r)
    (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c)) (c d : Fin D.components)
    (p : SlotPattern (k1+k2)) (M : NormalMatching D c d p) (x : PositiveLengths r)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    Integrable (fun Y : PieceTuple (G:=G) D x.val=>
      signedCoordinate W0 S0 D st R j f.val x c (Y c)*
        signedCoordinate W0 S0 D st S k q.val x d (Y d)) (pieceWP (G:=G) D x.val) ∧
    (∫Y : PieceTuple (G:=G) D x.val,
      signedCoordinate W0 S0 D st R j f.val x c (Y c)*
        signedCoordinate W0 S0 D st S k q.val x d (Y d) ∂pieceWP (G:=G) D x.val)=
      (∏v∈(Finset.univ.erase c).erase d,
        (G.wpMeasure (D.genus v) (D.boundaryCount v) (D.boundaryLengths x.val v) univ).toReal)*
        sourceWPIntegral F (D.genus c) (cuspCount D c) k1
          (stable_cusp_first D c (firstPhysicalLab D c d p M) (st c))
          (firstSourceLengths p (positiveLengthEquiv M.2.2.1.symm x)).val
          (firstSourceLengths p (positiveLengthEquiv M.2.2.1.symm x)).property R hR j hj f*
        sourceWPIntegral F (D.genus d) (cuspCount D d) k2
          (stable_cusp_first D d (secondPhysicalLab D c d p M) (st d))
          (secondSourceLengths p (positiveLengthEquiv M.2.2.1.symm x)).val
          (secondSourceLengths p (positiveLengthEquiv M.2.2.1.symm x)).property S hS k hk q:=by
  have hp:=actual_two_source_root_integrals W0 S0 F hF D st c d
    (matching_roots_distinct D c d p M)
    (firstPhysicalLab D c d p M) (secondPhysicalLab D c d p M) x R S hR hS j k hj hk f q
  simpa only [first_source_vector p D c d M x,second_source_vector p D c d M x] using hp

end WP.V5.Stage1.PairSourceWeight
