import Papers.WP.Proof.Local.TwoRootKernelFold.OrderedProfileKernel
import Papers.WP.Proof.Local.TwoRootKernelFold.PrintedOrderedKernel

/-! The printed physical ordered density on each actual exterior profile. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open scoped Classical ENNReal BigOperators

namespace WP.V5.Stage1.PairKernelFold

open WP.External WP.Critical WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre
open WP.V5.Spectral WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.CutEdgeReindex WP.V5.GenuineChildCut WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.PairSourceWeight
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile
open WP.V5.Stage1.PairTypedOuter WP.V5.Stage1.PairTypedSigned WP.V5.Stage1.PairSigned

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} (F : FibreFamily G)

/-- Each actual exterior genus profile keeps its original positive signed
part, complete labels, fixed root types and common edge Jacobian. -/
theorem printed_ordered_exterior_profile_density {n k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ) (g : ℕ)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (x : PositiveLengths (Fintype.card p.Edge))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (A : Finset (Fin (Finset.univ \
      ({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1)))).card → ℕ))
    (hA : ∀ a ∈ A, (∑ j,a j) = g -
      genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1)
        {selectedRoots p 0,selectedRoots p 1} h) :
    let T := twoRootSkeleton p (Equiv.refl _)
    let U : Finset _ := {selectedRoots p 0,selectedRoots p 1}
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
    (∑' t : ExteriorInner n p,
      if outsideGenus U t.1 ∈ A then
        printedNNTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
          R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x
      else 0) =
    ((∏ e, ENNReal.ofReal (x.val e)) *
      (((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹)) *
      (ENNReal.ofReal (cuspVolume G g n))⁻¹ *
      ((ENNReal.ofReal t0 * ENNReal.ofReal t1) *
        ENNReal.ofReal (profileKernel P G T U h d g n A x.val)) := by
  let U : Finset _ := {selectedRoots p 0,selectedRoots p 1}
  let M := max (2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1)
    (2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2)
  have hm0 : 2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1 ≤ M+2 :=
    (le_max_left _ _).trans (Nat.le_add_right _ _)
  have hm1 : 2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2 ≤ M+2 :=
    (le_max_right _ _).trans (Nat.le_add_right _ _)
  dsimp only
  have hPrinted := @printed_ordered_exterior_filtered_eq_uncapped P G F n k1 k2 p h d g x
    R S hR hS j k hj hk f q (fun a => outsideGenus U a ∈ A) (fun _ => inferInstance)
  dsimp only [U] at hPrinted
  rw [hPrinted]
  have ht := admissible_profile_joint_kernel_at_fixed_types F (n := n) p hConn h d g M st0 st1 hm0 hm1
    x R S hR hS j k hj hk f q A hA
  dsimp only at ht
  rw [← ht]
  let prefactor : ℝ≥0∞ := ((∏ e, ENNReal.ofReal (x.val e)) *
    (((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹)) *
      (ENNReal.ofReal (cuspVolume G g n))⁻¹
  apply congrArg (prefactor * ·)
  apply tsum_congr
  intro a
  exact congrArg (fun z : ℝ≥0∞ => if outsideGenus U a.1 ∈ A then z else 0)
    (uncapped_admissible_fixed_root_term F p hConn h d g M hm0 hm1 x R S hR hS j k hj hk f q a)

end WP.V5.Stage1.PairKernelFold
