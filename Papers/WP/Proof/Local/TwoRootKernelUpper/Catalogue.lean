import Papers.WP.Proof.Local.TwoRootKernelUpper.Degrees
import Papers.WP.Proof.Local.TwoRootIndependentKernel.Coverage
import Papers.WP.Proof.Local.TwoRootPooledCodes.Catalogue

/-! Actual original catalogue bound at fixed two root-degrees. It uses
ONE true cut classification/index normalization, not a coarse orbit count. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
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
/-- Fixed-degree ORIGINAL actual root-pair WP catalogue is bounded by one
independent joint allocation kernel with coefficient exactly ONE. Both
separate slot factorials remain explicit; no small-vertex prefix is assumed. -/
theorem fixed_degree_catalogue_WP_le_kernel (T : MulticurveTopology.{u,v,w,z} G H)
    (g n r M : ℕ) (hLarge : 2*(M+2)<g) (k1 k2 : ℕ) (x : PositiveLengths r)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑o : T.Orbit g n r,T.coefficient o*
      (∑rho : Fin 2→Fin (T.cut o).components,
        if WP.V5.Stage1.PairCutCover.Eligible (T.cut o) M rho ∧
          Fintype.card (CarrierSide (T.cut o) (rho 0))=k1 ∧
          Fintype.card (CarrierSide (T.cut o) (rho 1))=k2 then
          (∫⁻Y : PieceTuple (G:=G) (T.cut o) x.val,
            componentFibre W0 S0 (T.cut o) (T.cut_stable o) R j
              (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
              (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal (rho 0) ⟨x,Y⟩*
            componentFibre W0 S0 (T.cut o) (T.cut_stable o) S k
              (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
              (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal (rho 1) ⟨x,Y⟩
              ∂pieceWP (G:=G) (T.cut o) x.val) else 0))≤
      ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
        ∑'p : SlotPattern (k1+k2),
          ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ) ×
            (Fin n→Fin (Fintype.card (Vertex p)+1)),∑'e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
          admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q:=by
  calc
    _≤∑o : T.Orbit g n r,T.coefficient o*
        (((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
          ∑'p : SlotPattern (k1+k2),∑'rho : Fin 2→Fin (T.cut o).components,
            ∑'N : NormalMatching (T.cut o) (rho 0) (rho 1) p,
              admissiblePositiveKernel F g M p
                (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p N).1
                (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p N).2.1
                x R S hR hS j k hj hk f q):=by
      apply Finset.sum_le_sum
      intro o _ho
      apply mul_le_mul' le_rfl
      exact fixed_degree_actual_WP_le_joint_codes W0 S0 F hF (T.cut o) (T.cut_stable o)
        (T.cut_connected o) g M (T.cut_euler o) hLarge k1 k2 x R S hR hS j k hj hk f q
    _=(((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
        ∑'p : SlotPattern (k1+k2),∑o : T.Orbit g n r,T.coefficient o*
          (∑'rho : Fin 2→Fin (T.cut o).components,
            ∑'N : NormalMatching (T.cut o) (rho 0) (rho 1) p,
              admissiblePositiveKernel F g M p
                (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p N).1
                (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p N).2.1
                x R S hR hS j k hj hk f q)):=by
      rw [←tsum_fintype (L:=.unconditional _)]
      conv_lhs=>arg 1;intro o;rw [mul_left_comm]
      rw [ENNReal.tsum_mul_left]
      congr 1
      conv_lhs=>arg 1;intro o;rw [←ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      simp only [tsum_fintype]
    _≤_:=by
      apply mul_le_mul' le_rfl
      apply ENNReal.tsum_le_tsum
      intro p
      by_cases h3 : 3≤Fintype.card (Vertex p)+1
      · exact actual_pooled_code_catalogue_le T p h3
          (fun a e=>admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q)
      · have hz (a : (Fin (Fintype.card (Vertex p)+1)→ℕ) ×
            (Fin n→Fin (Fintype.card (Vertex p)+1))) (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) :
            admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q=0:=by
          by_contra hne
          exact h3 (admissible_kernel_nonzero_components_ge_three p e F g M hLarge a x
            R S hR hS j k hj hk f q hne)
        simp only [hz,tsum_zero,mul_zero,Finset.sum_const_zero,le_refl]

end WP.V5.Stage1.PairKernelUpper
