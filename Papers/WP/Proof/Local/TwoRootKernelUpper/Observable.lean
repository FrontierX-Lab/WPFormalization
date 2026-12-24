import Papers.WP.Proof.Local.TwoRootKernelUpper.Catalogue
import Papers.WP.Proof.Local.TwoRootWPProduct.Product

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

/-- Exact degree disintegration of an arbitrary actual eligible root-pair
weight. Each root pair appears exactly once, without a root-count bound. -/
theorem eligible_weight_degree_partition {n r : ℕ} (D : MulticurveCutData n r)
    (M : ℕ) (value : (Fin 2→Fin D.components)→ℝ≥0∞) :
    (∑rho : Fin 2→Fin D.components,
      if WP.V5.Stage1.PairCutCover.Eligible D M rho then value rho else 0)=
      ∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),
        ∑rho : Fin 2→Fin D.components,
          if WP.V5.Stage1.PairCutCover.Eligible D M rho ∧
            Fintype.card (CarrierSide D (rho 0))=k1 ∧
            Fintype.card (CarrierSide D (rho 1))=k2 then value rho else 0:=by
  calc
    _=∑rho : Fin 2→Fin D.components,
        ∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),
          if WP.V5.Stage1.PairCutCover.Eligible D M rho ∧
            Fintype.card (CarrierSide D (rho 0))=k1 ∧
            Fintype.card (CarrierSide D (rho 1))=k2 then value rho else 0:=by
      apply Finset.sum_congr rfl
      intro rho _hrho
      by_cases he : WP.V5.Stage1.PairCutCover.Eligible D M rho
      · simp only [he,true_and,ite_true]
        exact (eligible_degree_partition D rho he (value rho)).symm
      · simp only [he,false_and,ite_false,Finset.sum_const_zero]
    _=_:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k1 _hk1
      rw [Finset.sum_comm]

/-- The literal actual pairObservable decomposes into the unique TWO
independent physical-slot degrees, before any numerical upper bound. -/
theorem actual_pairObservable_degree_partition {n r : ℕ}
    (D : MulticurveCutData n r) (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (M : ℕ) (x : PositiveLengths r) (R S : ℝ) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q) :
    (∫⁻Y : PieceTuple (G:=G) D x.val,
      OrderedPairCut.pairObservable W0 S0 D st M R S j k f hf q hq ⟨x,Y⟩
        ∂pieceWP (G:=G) D x.val)=
      ∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),
        ∑rho : Fin 2→Fin D.components,
          if WP.V5.Stage1.PairCutCover.Eligible D M rho ∧
            Fintype.card (CarrierSide D (rho 0))=k1 ∧
            Fintype.card (CarrierSide D (rho 1))=k2 then
            (∫⁻Y : PieceTuple (G:=G) D x.val,
              componentFibre W0 S0 D st R j f hf (rho 0) ⟨x,Y⟩*
                componentFibre W0 S0 D st S k q hq (rho 1) ⟨x,Y⟩
                  ∂pieceWP (G:=G) D x.val) else 0:=by
  rw [WP.V5.Stage1.PairWPProduct.actual_pairObservable_WP_product]
  rw [←eligible_weight_degree_partition]
  apply Finset.sum_congr rfl
  intro rho _hrho
  by_cases he : WP.V5.Stage1.PairCutCover.Eligible D M rho
  · rw [ite_eq_left he,ite_eq_left he]
    exact (WP.V5.Stage1.PairWPProduct.actual_two_component_WP_product
      W0 S0 D st R S j k f hf q hq x (rho 0) (rho 1)
        (fun hh=>by
          have h01 : (0 : Fin 2)=1:=he.1 hh
          exact (by decide : (0 : Fin 2)≠1) h01)).symm
  · rw [ite_eq_right he,ite_eq_right he]

include hF in
/-- ORIGINAL actual catalogue pair functional is bounded by the joint
independent admissible kernels. The TWO slot factorials and finite degree
boxes are exact; no orbit-count or independent pattern product is used. -/
theorem actual_catalogue_WP_le_joint_kernels (T : MulticurveTopology.{u,v,w,z} G H)
    (g n r M : ℕ) (hLarge : 2*(M+2)<g) (x : PositiveLengths r)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑o : T.Orbit g n r,T.coefficient o*
      (∫⁻Y : PieceTuple (G:=G) (T.cut o) x.val,
        OrderedPairCut.pairObservable W0 S0 (T.cut o) (T.cut_stable o) M R S j k
          (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
          (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
          (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
          (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal ⟨x,Y⟩
          ∂pieceWP (G:=G) (T.cut o) x.val))≤
      ∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),
        ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
          ∑'p : SlotPattern (k1+k2),
            ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ) ×
              (Fin n→Fin (Fintype.card (Vertex p)+1)),
              ∑'e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
                admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q:=by
  simp_rw [actual_pairObservable_degree_partition,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k1 _hk1
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k2 _hk2
  simpa only [Finset.mul_sum] using
    fixed_degree_catalogue_WP_le_kernel W0 S0 F hF T g n r M hLarge k1 k2 x
      R S hR hS j k hj hk f q

end WP.V5.Stage1.PairKernelUpper
