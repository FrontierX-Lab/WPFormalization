import Papers.WP.Proof.Spectral.Huang.ActualJointAllocation.Integral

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
namespace WP.V5.AHJointAllocation
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.CutEdgeReindex
open WP.V5.Stage1.PositivePairSource WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PairKernelFold
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries WP.V5.AHJointKernel
open WP.V5.OrbitalPartition WP.V5.NSSecond WP.V5.Stage1

/-- Pure finite weighted summation. The two slot degree indices remain
ordered and no combined factorial or cardinality bound is substituted. -/
theorem finite_rank_degree_comm (b c:ℕ) (v:ℕ→ℕ→ℕ→ℝ≥0∞):
    (∑r∈Finset.range b,(r.factorial:ℝ≥0∞)⁻¹*
      ∑k1∈Finset.range c,∑k2∈Finset.range c,
        ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*v r k1 k2)=
    ∑k1∈Finset.range c,∑k2∈Finset.range c,
      ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
        ∑r∈Finset.range b,(r.factorial:ℝ≥0∞)⁻¹*v r k1 k2:=by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k1 _hk1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k2 _hk2
  apply Finset.sum_congr rfl
  intro r _hr
  ac_rfl

variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- Exact physical-rank cancellation and full cusp/genus allocation
fold. Every nominal joint pattern contributes once at its actual rank. -/
theorem ordered_allocations_eq_finite_joint_types (g n m:ℕ)
    (W:ℝ) (f q:ℝ→ℝ) (R S B C:ℝ) (hf:HuangTest f R B) (hq:HuangTest q S C)
    (hfn:∀t,0≤f t) (hqn:∀t,0≤q t):
    (∑r∈Finset.range (2*(m+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      ∑k1∈Finset.range (m+3),∑k2∈Finset.range (m+3),
        ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
          ∑'p:SlotPattern (k1+k2),
            ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
              ∑'e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
                ∫⁻x:PositiveLengths r,admissibleOrbitalKernel M g m p a e x f q R S*
                  ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W))=
    ∑k1∈Finset.range (m+3),∑k2∈Finset.range (m+3),
      ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
        ∑p:SlotPattern (k1+k2),
          if (twoRootSkeleton p (Equiv.refl _)).Connected then
            ∑t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)),
              ∫⁻x:PositiveLengths (Fintype.card (SlotPattern.Edge p)),
                typeKernel M g m (n:=n) p t x f q R S*∏i,ENNReal.ofReal (x.val i)
                  ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W)
          else 0:=by
  rw [finite_rank_degree_comm]
  apply Finset.sum_congr rfl
  intro k1 _hk1
  apply Finset.sum_congr rfl
  intro k2 _hk2
  congr 1
  simp only [tsum_fintype]
  rw [original_orbital_bounded_rank_integrals W0 Slices M N g m n W R S B C f q hf hq]
  apply Finset.sum_congr rfl
  intro p _hp
  by_cases hConn:(twoRootSkeleton p (Equiv.refl _)).Connected
  · rw [ite_eq_left hConn]
    exact allocation_integrals_eq_finite_types W0 Slices M N g m p hConn W f q R S B C hf hq hfn hqn
  · rw [ite_eq_right hConn]
    apply ENNReal.tsum_eq_zero.mpr
    intro a
    have hz(x:PositiveLengths (Fintype.card (SlotPattern.Edge p))):
        admissibleOrbitalKernel M g m p a (Equiv.refl _) x f q R S=0:=by
      unfold admissibleOrbitalKernel
      simp only [hConn,and_false,ite_false]
    simp only [hz,zero_mul,lintegral_zero]

include W0 Slices N in
/-- ORIGINAL ambient unbased NS product to the complete SAME-M actual
two-root kernel, all original labelled cusps/genus allocations summed.
The coefficient is precisely 1/(k1!k2!), with ordered roots and ONEJac;
the literal original overlap is kept for its independent O(g) estimate. -/
theorem original_nonsimple_wp_product_le_finite_joint_kernel
    (Top:MulticurveTopology.{u,v,w,z} G H) {g n:ℕ} (hg:WP.Stable g n)
    (T:ℝ) (hg3:3≤g) (hLarge:2*(JointTopology.eulerCap (4*T)+2)<g)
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
  have hu:=original_nonsimple_wp_product_le_joint_allocations W0 Slices M N Top hg T hg3 hLarge
    f q B C hf hq hfn hqn
  rw [ordered_allocations_eq_finite_joint_types W0 Slices M N g n (JointTopology.eulerCap (4*T))
    (2*T) f q T T B C hf hq hfn hqn] at hu
  exact hu

end WP.V5.AHJointAllocation
