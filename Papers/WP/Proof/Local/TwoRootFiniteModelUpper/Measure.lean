import Papers.WP.Proof.Local.TwoRootKernelLimit.Weighted
import Papers.WP.Proof.Local.TwoRootKernelFold.FiniteFold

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
/-- Actual fixed-root joint terms are measurable by the SAME original
labelled-allocation formula and actual child integrals, without a new
WP slice measurability assumption or a model-regularity field. -/
theorem measurable_actual_fixed_root_term {n k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1)→ℕ) (g M : ℕ)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (cap0 : 2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤M+2)
    (cap1 : 2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤M+2)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    Measurable (fun x : PositiveLengths (Fintype.card (SlotPattern.Edge p))=>
      let L0:=firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
      let L1:=secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
      ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 st0
        L0.val L0.property R hR j hj (positiveTest f)/
          wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
            (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val))*
      ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 st1
        L1.val L1.property S hS k hk (positiveTest q)/
          wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
            (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val))*
      ENNReal.ofReal (jointKernel P G (twoRootSkeleton p (Equiv.refl _))
        {selectedRoots p 0,selectedRoots p 1} h d g n x.val)):=by
  let U : Finset (Fin (Fintype.card (Vertex p)+1)):={selectedRoots p 0,selectedRoots p 1}
  let V:=fun (a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
      (x : PositiveLengths (Fintype.card (SlotPattern.Edge p)))=>
    if (∀i∈U,a.1 i=h i) ∧ (∀i∈U,cutCuspHistogram a.2 i=d i) then
      admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0
  have hm (a) : Measurable (V a):=by
    by_cases ha : (∀i∈U,a.1 i=h i) ∧ (∀i∈U,cutCuspHistogram a.2 i=d i)
    · simpa only [V,ite_eq_left ha] using
        measurable_admissible_positive_kernel W0 S0 F hF g M p a (Equiv.refl _)
          R S hR hS j k hj hk f q
    · simpa only [V,ite_eq_right ha] using
        (measurable_const : Measurable (fun _ : PositiveLengths (Fintype.card (SlotPattern.Edge p))=>(0 : ℝ≥0∞)))
  have hh : (fun x=>∑'a,V a x)=(fun x : PositiveLengths (Fintype.card (SlotPattern.Edge p))=>
      let L0:=firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
      let L1:=secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
      ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 st0
        L0.val L0.property R hR j hj (positiveTest f)/
          wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
            (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val))*
      ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 st1
        L1.val L1.property S hS k hk (positiveTest q)/
          wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
            (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val))*
      ENNReal.ofReal (jointKernel P G (twoRootSkeleton p (Equiv.refl _))
        {selectedRoots p 0,selectedRoots p 1} h d g n x.val)):=by
    funext x
    exact admissible_joint_kernel_at_fixed_types F (n:=n) p hConn h d g M st0 st1 cap0 cap1 x
      R S hR hS j k hj hk f q
  rw [←hh]
  exact Measurable.tsum hm

end WP.V5.Stage1.PairModelUpper
