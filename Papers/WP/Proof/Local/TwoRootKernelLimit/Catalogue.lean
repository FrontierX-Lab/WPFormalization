import Papers.WP.Proof.Local.TwoRootKernelLimit.Numeric
import Papers.WP.Proof.Local.TwoRootKernelLimit.Ratios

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
namespace WP.V5.Stage1.PairKernelLimit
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

open WP.V5.Stage1.PairFunctional WP.V5.Spectral WP.V5.GenuineChildCut
open WP.V5.Stage1.PairSourceWeight WP.V5.CutEdgeReindex WP.V5.Stage1.PairKernelUpper
private theorem finite_weighted_lintegral_le {alpha iota : Type*} [MeasurableSpace alpha]
    (mu : Measure alpha) (s : Finset iota) (a : iota→ℝ≥0∞) (v : iota→alpha→ℝ≥0∞) :
    (∑i∈s,a i*(∫⁻x,v i x ∂mu))≤∫⁻x,∑i∈s,a i*v i x ∂mu:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp only [Finset.sum_empty,lintegral_zero,le_refl]
  | @insert i s hi ih=>
    simp only [Finset.sum_insert hi]
    exact (add_le_add (lintegral_const_mul_le (a i) (v i)) ih).trans (le_lintegral_add _ _)

include hF in
/-- ORIGINAL finite actual orbit integrals are dominated by ONE joint
code kernel integral. Moving the finite catalogue into the lower integral
uses genuine superadditivity, so no extra source-measurability field. -/
theorem actual_cut_catalogue_integrals_le_kernels (T : MulticurveTopology.{u,v,w,z} G H)
    (g n r M : ℕ) (hLarge : 2*(M+2)<g) (W R S : ℝ) (hR : 0≤R) (hS : 0≤S)
    (j k : ℕ) (hj : 0<j) (hk : 0<k) (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑o : T.Orbit g n r,T.coefficient o*
      ∫⁻x : PositiveLengths r,(∫⁻Y : PieceTuple (G:=G) (T.cut o) x.val,
        OrderedPairCut.pairObservable W0 S0 (T.cut o) (T.cut_stable o) M R S j k
          (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
          (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
          (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
          (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal ⟨x,Y⟩
          ∂pieceWP (G:=G) (T.cut o) x.val)*∏i,ENNReal.ofReal (x.val i)
        ∂positiveLengthMeasure.restrict (physicalBox r W))≤
      ∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),
        ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
          ∑'p : SlotPattern (k1+k2),
            ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
              ∑'e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
                ∫⁻x : PositiveLengths r,
                  admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q*
                    ∏i,ENNReal.ofReal (x.val i)
                      ∂positiveLengthMeasure.restrict (physicalBox r W):=by
  let Q : T.Orbit g n r→PositiveLengths r→ℝ≥0∞:=fun o x=>(∫⁻Y : PieceTuple (G:=G) (T.cut o) x.val,
        OrderedPairCut.pairObservable W0 S0 (T.cut o) (T.cut_stable o) M R S j k
          (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
          (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
          (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
          (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal ⟨x,Y⟩
          ∂pieceWP (G:=G) (T.cut o) x.val)
  let J:=fun x : PositiveLengths r=>∏i,ENNReal.ofReal (x.val i)
  calc
    _≤∫⁻x : PositiveLengths r,∑o : T.Orbit g n r,T.coefficient o*(Q o x*J x)
        ∂positiveLengthMeasure.restrict (physicalBox r W):=
      finite_weighted_lintegral_le _ Finset.univ T.coefficient (fun o x=>Q o x*J x)
    _=(∫⁻x : PositiveLengths r,(∑o : T.Orbit g n r,T.coefficient o*Q o x)*J x
        ∂positiveLengthMeasure.restrict (physicalBox r W)):=by
      apply lintegral_congr_ae
      filter_upwards [] with x
      simp only [Finset.sum_mul,mul_assoc]
    _≤_:=actual_catalogue_integral_le_joint_kernels W0 S0 F hF T g n r M hLarge W R S
      hR hS j k hj hk f q

include hF in
/-- Tonelli in the ONE original independent physical box, after exact
rank cancellation and before the actual allocation-to-jointKernel fold. -/
theorem canonical_allocation_integral {g M n k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (W R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),
      (∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
        admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q)*
          ∏i,ENNReal.ofReal (x.val i)
            ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W))=
      ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
        ∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),
          admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q*
            ∏i,ENNReal.ofReal (x.val i)
              ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W):=by
  simp_rw [←ENNReal.tsum_mul_right]
  apply lintegral_tsum
  intro a
  apply Measurable.aemeasurable
  exact (measurable_admissible_positive_kernel W0 S0 F hF g M p a (Equiv.refl _)
    R S hR hS j k hj hk f q).mul
    (Finset.measurable_prod _ (fun i _=>((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal))

end WP.V5.Stage1.PairKernelLimit
