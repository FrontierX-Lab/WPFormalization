import Papers.WP.Proof.Local.TwoRootKernelUpper.RootDegrees
import Papers.WP.Proof.Local.TwoRootIndependentKernel.Domination

/-! A fixed pair of ORIGINAL physical root degrees is dominated by the
same joint-code sum, retaining both slot factorials and actual WP values. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairKernelUpper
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

include hF in
/-- Fixed actual degree fibre, no chosen-root invariance premise and no
extra count bound. Roots outside that fibre contribute zero. -/
theorem fixed_degree_actual_WP_le_joint_codes {n r : ℕ}
    (D : MulticurveCutData n r) (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (hConn : D.ConnectedWithin Finset.univ) (g M : ℕ)
    (hEuler : (∑v : Fin D.components,D.genus v)+r+1=g+D.components)
    (hLarge : 2*(M+2)<g) (k1 k2 : ℕ) (x : PositiveLengths r)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑rho : Fin 2→Fin D.components,
      if WP.V5.Stage1.PairCutCover.Eligible D M rho ∧
        Fintype.card (CarrierSide D (rho 0))=k1 ∧ Fintype.card (CarrierSide D (rho 1))=k2 then
        (∫⁻Y : PieceTuple (G:=G) D x.val,
          componentFibre W0 S0 D st R j (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
            (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal (rho 0) ⟨x,Y⟩*
          componentFibre W0 S0 D st S k (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
            (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal (rho 1) ⟨x,Y⟩
            ∂pieceWP (G:=G) D x.val) else 0)≤
      ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
        ∑'p : SlotPattern (k1+k2),∑'rho : Fin 2→Fin D.components,
          ∑'N : NormalMatching D (rho 0) (rho 1) p,
            admissiblePositiveKernel F g M p
              (completeAllocationMatchingEquiv D (rho 0) (rho 1) p N).1
              (completeAllocationMatchingEquiv D (rho 0) (rho 1) p N).2.1
              x R S hR hS j k hj hk f q:=by
  calc
    _≤∑rho : Fin 2→Fin D.components,
        ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
          (∑'p : SlotPattern (k1+k2),∑'N : NormalMatching D (rho 0) (rho 1) p,
            admissiblePositiveKernel F g M p
              (completeAllocationMatchingEquiv D (rho 0) (rho 1) p N).1
              (completeAllocationMatchingEquiv D (rho 0) (rho 1) p N).2.1
              x R S hR hS j k hj hk f q):=by
      apply Finset.sum_le_sum
      intro rho _hr
      by_cases he : WP.V5.Stage1.PairCutCover.Eligible D M rho ∧
          Fintype.card (CarrierSide D (rho 0))=k1 ∧ Fintype.card (CarrierSide D (rho 1))=k2
      · rw [ite_eq_left he]
        let L1 : Fin k1≃CarrierSide D (rho 0):=(Fintype.equivFinOfCardEq he.2.1).symm
        let L2 : Fin k2≃CarrierSide D (rho 1):=(Fintype.equivFinOfCardEq he.2.2).symm
        exact actual_eligible_WP_le_joint_kernel W0 S0 F hF D st hConn g M hEuler hLarge rho he.1
          L1 L2 x R S hR hS j k hj hk f q
      · rw [ite_eq_right he]
        exact zero_le
    _=_:=by
      rw [←tsum_fintype (L:=.unconditional _),ENNReal.tsum_mul_left,ENNReal.tsum_comm]

end WP.V5.Stage1.PairKernelUpper
