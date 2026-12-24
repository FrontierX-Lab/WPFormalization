import Papers.WP.Proof.Local.TwoRootFiniteModelUpper.Measure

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
namespace WP.V5.Stage1.PairModelUpper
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
open WP.Critical
open WP.V5.Stage1.PairKernelLimit WP.V5.Stage1.PairKernelFold
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PositivePairSource WP.V5.Stage1.RootedGenus
include hF in
/-- Tonelli on the ONE original physical box, with ALL original
labelled cusp/genus allocations folded into a fixed finite root-type box.
No ambient-dependent count or multiplicity factor is inserted. -/
theorem integrated_actual_allocation_finite_root_types (g M : ℕ) {n k1 k2 : ℕ}
    (p : SlotPattern (k1+k2)) (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) (W : ℝ) :
    (∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),
      (∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
        admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q)*
        (∏i,ENNReal.ofReal (x.val i)) ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W))=
    ∑t : (Fin 2→Fin (M+3))×(Fin 2→Fin (M+3)),
      ∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),
        (let h:=fun v : Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.1 0).val else (t.1 1).val
        let d:=fun v : Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.2 0).val else (t.2 1).val
        if hs : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
          WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧
          2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤M+2 ∧
          2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤M+2 then
          let L0:=firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          let L1:=secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 hs.1
            L0.val L0.property R hR j hj (positiveTest f) /
            wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
              (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val))*
          ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 hs.2.1
            L1.val L1.property S hS k hk (positiveTest q) /
            wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
              (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val))*
          ENNReal.ofReal (jointKernel P G (twoRootSkeleton p (Equiv.refl _))
            ({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1))) h d g n x.val)
        else 0)*(∏i,ENNReal.ofReal (x.val i)) ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W):=by
  let term : ((Fin 2→Fin (M+3))×(Fin 2→Fin (M+3)))→PositiveLengths (Fintype.card (SlotPattern.Edge p))→ℝ≥0∞:=fun t x=>
    let h:=fun v : Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.1 0).val else (t.1 1).val
        let d:=fun v : Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.2 0).val else (t.2 1).val
        if hs : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
          WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧
          2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤M+2 ∧
          2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤M+2 then
          let L0:=firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          let L1:=secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 hs.1
            L0.val L0.property R hR j hj (positiveTest f) /
            wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
              (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val))*
          ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 hs.2.1
            L1.val L1.property S hS k hk (positiveTest q) /
            wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
              (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val))*
          ENNReal.ofReal (jointKernel P G (twoRootSkeleton p (Equiv.refl _))
            ({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1))) h d g n x.val)
        else 0
  change _=∑t,∫⁻x,term t x*(∏i,ENNReal.ofReal (x.val i)) ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W)
  have hm (t : (Fin 2→Fin (M+3))×(Fin 2→Fin (M+3))) : Measurable (term t):=by
    let h:=fun v : Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.1 0).val else (t.1 1).val
    let d:=fun v : Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.2 0).val else (t.2 1).val
    change Measurable (fun x : PositiveLengths (Fintype.card (SlotPattern.Edge p))=>
        if hs : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
          WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧
          2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤M+2 ∧
          2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤M+2 then
          let L0:=firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          let L1:=secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 hs.1
            L0.val L0.property R hR j hj (positiveTest f) /
            wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
              (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val))*
          ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 hs.2.1
            L1.val L1.property S hS k hk (positiveTest q) /
            wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
              (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val))*
          ENNReal.ofReal (jointKernel P G (twoRootSkeleton p (Equiv.refl _))
            ({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1))) h d g n x.val)
        else 0)
    by_cases hs : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
      WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧
      2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤M+2 ∧
      2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤M+2
    · simp only [dite_eq_left hs]
      exact measurable_actual_fixed_root_term W0 S0 F hF (n:=n) p hConn h d g M hs.1 hs.2.1
          hs.2.2.1 hs.2.2.2 R S hR hS j k hj hk f q
    · simp only [dite_eq_right hs]
      exact (measurable_const : Measurable (fun _ : PositiveLengths (Fintype.card (SlotPattern.Edge p))=>(0 : ℝ≥0∞)))
  have hJ : Measurable (fun x : PositiveLengths (Fintype.card (SlotPattern.Edge p))=>(∏i,ENNReal.ofReal (x.val i))):=
    Finset.measurable_prod _ (fun i _=>((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal)
  calc
    _=(∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),(∑t,term t x)*(∏i,ENNReal.ofReal (x.val i)) ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W)):=by
      apply lintegral_congr_ae
      filter_upwards [] with x
      exact congrArg (fun v : ℝ≥0∞=>v*(∏i,ENNReal.ofReal (x.val i)))
        (all_admissible_allocations_finite_joint_kernels F g M p hConn x R S hR hS j k hj hk f q)
    _=(∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),(∑t,term t x*(∏i,ENNReal.ofReal (x.val i))) ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W)):=by
      simp only [Finset.sum_mul]
    _=_:=lintegral_finsetSum Finset.univ (fun t _=>(hm t).mul hJ)

end WP.V5.Stage1.PairModelUpper
