import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.FullKernel
import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.EmptyActual
import Papers.WP.Proof.Local.TwoRootIndependentKernel.Admissible

/-! Discharge the actual constant-on-complete-matching weight condition:
the original pieceWP product equals the independent joint allocation kernel. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.FullPairAdmissible
open WP.V5.Stage1.JointPositiveKernel
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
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

include hF in
/-- Full actual WP/source dictionary for EACH complete matching, including
the genuine no-exterior branch. It retains the actual original product
measure, original test functions and a single physical length array. -/
theorem actual_full_matching_positive_eq_admissible_kernel {n r k1 k2:ℕ}
    (D:MulticurveCutData n r)(st:∀v,WP.Stable (D.genus v) (D.boundaryCount v))
    (hConn:D.ConnectedWithin Finset.univ)(g B:ℕ)
    (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
    (rho:Fin 2→Fin D.components)(he:WP.V5.Stage1.PairCutCover.Eligible D B rho)
    (p:WP.V5.SourceUnbox.FullSlotPattern (k1+k2))
    (M:FullMatching D (rho 0) (rho 1) p)(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∫⁻Y:PieceTuple (G:=G) D x.val,
      componentFibre W0 S0 D st R j (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal (rho 0) ⟨x,Y⟩*
      componentFibre W0 S0 D st S k (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
        (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal (rho 1) ⟨x,Y⟩
      ∂pieceWP (G:=G) D x.val)=
      fullAdmissiblePositiveKernel F D (rho 0) (rho 1) p M g B x R S hR hS j k hj hk f q := by
  rcases M with (⟨⟨hb⟩,N⟩|⟨⟨hb⟩,N⟩)
  · exact actual_eligible_product_eq_admissible_kernel W0 S0 F hF D st hConn g B hEuler rho he
      (p.exterior hb) N x R S hR hS j k hj hk f q
  · exact actual_empty_positive_eq_admissible_kernel W0 S0 F hF D st hConn g B hEuler rho he
      p hb N x R S hR hS j k hj hk f q

end WP.V5.Stage1.FullPairAdmissible
