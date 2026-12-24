import Papers.WP.Proof.Local.CuspLargePairCut.Integrated
import Papers.WP.Proof.Spectral.Huang.ActualJointAllocation.Actual

/-! Actual ambient nonsimple product to the complete finite inherited-
type S2 kernel expression. No orbital moment is assumed, and no tuple
family is used to stand for AH. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.CuspPairCut
open WP.V5.AHPairWindows WP.V5.AHJointKernel WP.V5.AHJointAllocation
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.CutEdgeReindex
open WP.V5.Stage1.PositivePairSource WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PairKernelFold
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries WP.V5.AHJointKernel
open WP.V5.OrbitalPartition WP.V5.NSSecond WP.V5.Stage1

variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- ORIGINAL ambient unbased NS product to the complete SAME-M actual
two-root kernel, all original labelled cusps/genus allocations summed.
The coefficient is precisely 1/(k1!k2!), with ordered roots and ONEJac;
the literal original overlap is kept for its independent O(g) estimate. -/
theorem original_nonsimple_wp_product_le_finite_joint_kernel_cusp
    (Top:MulticurveTopology.{u,v,w,z} G H) {g n:ℕ} (hg:WP.Stable g n)
    (T:ℝ) (hn3:3≤n) (hCusp:2*(JointTopology.eulerCap (4*T)+2)<n)
    (f q:ℝ→ℝ) (B C:ℝ) (hf:HuangTest f T B) (hq:HuangTest q T C)
    (hfn:∀t,0≤f t) (hqn:∀t,0≤q t):
    (∫⁻X,ENNReal.ofReal (nonsimpleOrbital (A.model g n X) f T*
      nonsimpleOrbital (A.model g n X) q T) ∂G.wpMeasure g n (fun _=>0))≤
    (∑k1∈Finset.range (JointTopology.eulerCap (4*T)+3),
      ∑k2∈Finset.range (JointTopology.eulerCap (4*T)+3),
        ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
          ∑p:SlotPattern (k1+k2),
            if (twoRootSkeleton p (Equiv.refl _)).Connected then
              ∑t:(Fin 2→Fin (JointTopology.eulerCap (4*T)+3))×
                  (Fin 2→Fin (JointTopology.eulerCap (4*T)+3)),
                ∫⁻x:PositiveLengths (Fintype.card (SlotPattern.Edge p)),
                  typeKernel M g (JointTopology.eulerCap (4*T)) (n:=n) p t x f q T T*
                    ∏i,ENNReal.ofReal (x.val i)
                      ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) (2*T))
            else 0)+
      ∫⁻X,ENNReal.ofReal |intersectingPairSum (A.model g n X) f q T|
        ∂G.wpMeasure g n (fun _=>0):=by
  have hu:=original_nonsimple_wp_product_le_joint_allocations_cusp W0 Slices M N Top hg T hn3 hCusp
    f q B C hf hq hfn hqn
  rw [ordered_allocations_eq_finite_joint_types W0 Slices M N g n (JointTopology.eulerCap (4*T))
    (2*T) f q T T B C hf hq hfn hqn] at hu
  exact hu

end WP.V5.CuspPairCut
