import Papers.WP.Proof.Local.TwoRootKernelFold.UncappedJoint
import Papers.WP.Proof.Local.TwoCarrierHistogram.Coordinates
import Papers.WP.Proof.Local.ExteriorAllocation.Constraints

/-! The coefficient density for the two original ordered slot lists. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open Set MeasureTheory
open scoped Classical ENNReal BigOperators

namespace WP.V5.Stage1.PairKernelFold
open WP.External WP.Critical WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre
open WP.V5.Spectral WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex WP.V5.Stage1.PairSigned
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairRootBudget WP.V5.Stage1.PairHistogram
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.BoundaryGraph WP.Task2.CoefficientsWindows
open WP.V5.GenuineChildCut WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PositivePairSource
open WP.V5.Stage1.SkeletonSeries

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} (F : FibreFamily G)

/-- The exact normalized parent coefficient for these two actual root
types, with all exterior genus and cusp allocations. -/
theorem original_ordered_pair_parent_coefficient_ratio {n k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ) (g : ℕ)
    (hn : 1 ≤ n) (hParent : WP.Stable g n)
    (hN : d (selectedRoots p 0) + d (selectedRoots p 1) ≤ n)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (x : PositiveLengths (Fintype.card p.Edge)) :
    let T := twoRootSkeleton p (Equiv.refl _)
    let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
    jointKernel P G T U h d g n x.val / cuspVolume G g n =
      if genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1) U h ≤ g then
          ((n : ℝ)*(2*Real.pi^2)^((p.selfPairs : ℤ)-(k1 : ℤ)-(k2 : ℤ)) /
            ((d (selectedRoots p 0)).factorial * (d (selectedRoots p 1)).factorial)) *
          rootVolumeProduct P G T U h d x.val *
          (PowerSeries.coeff (n-(d (selectedRoots p 0)+d (selectedRoots p 1)))
            (boundaryGraphSeries P G (outsideDegrees T U) (outsideLengths T U x.val) g
              (genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1) U h)) /
              realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))
        else 0 := by
  let T := twoRootSkeleton p (Equiv.refl _)
  let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
  have hne : selectedRoots p 0 ≠ selectedRoots p 1 :=
    fun he => (by decide : (0 : Fin 2) ≠ 1) ((selectedRoots_injective p) he)
  have hRoot (i) (hi : i ∈ U) : WP.Stable (h i) (T.degree i+d i) := by
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simpa only [T, first_degree, Nat.add_comm] using st0
    · simpa only [T, second_degree, Nat.add_comm] using st1
  have hsum : (∑ i ∈ U,d i) = d (selectedRoots p 0)+d (selectedRoots p 1) :=
    Finset.sum_pair hne
  have hfac : (∏ i ∈ U, ((d i).factorial : ℝ)) =
      ((d (selectedRoots p 0)).factorial : ℝ) * ((d (selectedRoots p 1)).factorial : ℝ) :=
    Finset.prod_pair hne
  have hpows : -(Fintype.card p.Edge : ℤ) = (p.selfPairs : ℤ)-(k1 : ℤ)-(k2 : ℤ) := by
    have hCount := WP.V5.ExteriorSource.source_edge_balance p
    omega
  have hCoeff := actual_joint_parent_ratio P G T hConn U h d g n hn hParent hRoot
    (by rwa [hsum]) x.val (fun i => (x.property i).le)
  rw [hsum, hfac, hpows] at hCoeff
  exact hCoeff

/-- The original positive ordered-pair density, with both independent slot
factorials, one physical twist Jacobian and the full exterior coefficient.
The cap in the old kernel proof has been removed before normalization. -/
theorem original_ordered_pair_coefficient_density {n k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ) (g : ℕ)
    (hn : 1 ≤ n) (hParent : WP.Stable g n)
    (hN : d (selectedRoots p 0) + d (selectedRoots p 1) ≤ n)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (x : PositiveLengths (Fintype.card p.Edge))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    let T := twoRootSkeleton p (Equiv.refl _)
    let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
    let L0 := firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
    let L1 := secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
    let t0 := sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 st0
      L0.val L0.property R hR j hj (positiveTest f) /
      wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
        (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val)
    let t1 := sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 st1
      L1.val L1.property S hS k hk (positiveTest q) /
      wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
        (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val)
    let W : ℝ≥0∞ := (∏ e, ENNReal.ofReal (x.val e)) *
      (((k1.factorial : ℝ≥0∞) * (k2.factorial : ℝ≥0∞))⁻¹)
    W * (ENNReal.ofReal (cuspVolume G g n))⁻¹ *
        (∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ) × (Fin n→Fin (Fintype.card (Vertex p)+1)),
          if (∀ i∈U,a.1 i=h i) ∧ (∀ i∈U,cutCuspHistogram a.2 i=d i) then
            uncappedPositiveKernel F g p a (Equiv.refl _) x R S hR hS j k hj hk f q
          else 0) =
      W * (ENNReal.ofReal t0 * ENNReal.ofReal t1) *
        ENNReal.ofReal (if genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1) U h ≤ g then
          ((n : ℝ)*(2*Real.pi^2)^((p.selfPairs : ℤ)-(k1 : ℤ)-(k2 : ℤ)) /
            ((d (selectedRoots p 0)).factorial * (d (selectedRoots p 1)).factorial)) *
          rootVolumeProduct P G T U h d x.val *
          (PowerSeries.coeff (n-(d (selectedRoots p 0)+d (selectedRoots p 1)))
            (boundaryGraphSeries P G (outsideDegrees T U) (outsideLengths T U x.val) g
              (genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1) U h)) /
              realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))
        else 0) := by
  let T := twoRootSkeleton p (Equiv.refl _)
  let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
  have hCoeff := original_ordered_pair_parent_coefficient_ratio (P := P) (G := G)
    p hConn h d g hn hParent hN st0 st1 x
  have hVol := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hParent hn
  have hNorm : ENNReal.ofReal (jointKernel P G T U h d g n x.val / cuspVolume G g n) =
      ENNReal.ofReal (jointKernel P G T U h d g n x.val) * (ENNReal.ofReal (cuspVolume G g n))⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos hVol, div_eq_mul_inv]
  dsimp only
  rw [uncapped_joint_kernel_at_fixed_types F p hConn h d g st0 st1 x R S hR hS j k hj hk f q]
  rw [← hCoeff, hNorm]
  dsimp only [T, U]
  ac_rfl

end WP.V5.Stage1.PairKernelFold
