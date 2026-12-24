import Papers.WP.Proof.Local.TwoRootKernelFold.Joint
import Papers.WP.Proof.Local.TwoCarrierCoupledRootBudget.Kernels

/-! The complete original ordered pair kernel, prior to coefficient extraction. -/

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
open WP.V5.Spectral WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.GenuineChildCut WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairRootBudget
open WP.V5.Stage1.PairSigned WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PositivePairSource
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.FullPairAdmissible
open WP.V5.Local.CutSlot WP.V5.Stage1.CutBoundary WP.V5.Stage1.JointPositiveKernel
open WP.V5.Stage1.TwoCarrierExactWP

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} (F : FibreFamily G)

/-- At the fixed original root types the chosen admissible root cap
does not change any labelled allocation term. -/
theorem uncapped_admissible_fixed_root_term {n k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ) (g : ℕ)
    (M : ℕ)
    (hm0 : 2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1 ≤ M+2)
    (hm1 : 2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2 ≤ M+2)
    (x : PositiveLengths (Fintype.card p.Edge))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (a : (Fin (Fintype.card (Vertex p)+1) → ℕ) ×
      (Fin n → Fin (Fintype.card (Vertex p)+1))) :
    let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
    (if (∀ i∈U,a.1 i=h i) ∧ (∀ i∈U,cutCuspHistogram a.2 i=d i) then
      uncappedPositiveKernel F g p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0) =
    (if (∀ i∈U,a.1 i=h i) ∧ (∀ i∈U,cutCuspHistogram a.2 i=d i) then
      admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0) := by
  let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
  let T := twoRootSkeleton p (Equiv.refl _)
  change (if (∀ i∈U,a.1 i=h i) ∧ (∀ i∈U,cutCuspHistogram a.2 i=d i) then
      uncappedPositiveKernel F g p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0) =
    (if (∀ i∈U,a.1 i=h i) ∧ (∀ i∈U,cutCuspHistogram a.2 i=d i) then
      admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0)
  by_cases hSel : (∀ i∈U,a.1 i=h i) ∧ (∀ i∈U,cutCuspHistogram a.2 i=d i)
  · let E := T.cutData a.1 a.2
    have hConnected : E.ConnectedWithin Finset.univ := hConn
    have h0 := hSel.1 (selectedRoots p 0) (by simp [U])
    have h1 := hSel.1 (selectedRoots p 1) (by simp [U])
    have hc0 : cuspCount E (selectedRoots p 0) = d (selectedRoots p 0) :=
      (cuspCount_histogram T a.1 a.2 _).trans (hSel.2 _ (by simp [U]))
    have hc1 : cuspCount E (selectedRoots p 1) = d (selectedRoots p 1) :=
      (cuspCount_histogram T a.1 a.2 _).trans (hSel.2 _ (by simp [U]))
    have hCap : ∀ i : Fin 2, 2*a.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i) ≤ M+2 := by
      intro i
      fin_cases i
      · change 2*a.1 (selectedRoots p 0)+E.boundaryCount (selectedRoots p 0) ≤ M+2
        rw [independent_first_boundary_count p (Equiv.refl _) a.1 a.2, h0, hc0]
        omega
      · change 2*a.1 (selectedRoots p 1)+E.boundaryCount (selectedRoots p 1) ≤ M+2
        rw [independent_second_boundary_count p (Equiv.refl _) a.1 a.2, h1, hc1]
        omega
    change (if (∀ i∈U,a.1 i=h i) ∧ (∀ i∈U,cutCuspHistogram a.2 i=d i) then _ else 0) =
      (if (∀ i∈U,a.1 i=h i) ∧ (∀ i∈U,cutCuspHistogram a.2 i=d i) then _ else 0)
    simp only [ite_eq_left hSel]
    have hT : T.Connected := hConn
    let HE := (∑ v, a.1 v)+Fintype.card p.Edge+1=g+(Fintype.card (Vertex p)+1)
    let HC := (∀ i : Fin 2, 2*a.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i) ≤ M+2)
    have hDef : CutAdmissible (g := g) E ↔
        (∀ v : Fin E.components, WP.Stable (E.genus v) (E.boundaryCount v)) ∧
          E.ConnectedWithin Finset.univ ∧ HE := Iff.rfl
    by_cases hs : ∀ v, WP.Stable (E.genus v) (E.boundaryCount v)
    · by_cases he : HE
      · have ha : CutAdmissible (g := g) E := hDef.mpr ⟨hs,hConnected,he⟩
        have hb : HE ∧ HC ∧ T.Connected := ⟨he,hCap,hT⟩
        dsimp only [HE, HC, E, T] at ha hb
        simp only [uncappedPositiveKernel, ite_eq_left ha, admissiblePositiveKernel, ite_eq_left hb]
      · have ha : ¬ CutAdmissible (g := g) E := fun ha => he (hDef.mp ha).2.2
        have hb : ¬ (HE ∧ HC ∧ T.Connected) := fun hb => he hb.1
        dsimp only [HE, HC, E, T] at ha hb
        simp only [uncappedPositiveKernel, ite_eq_right ha, admissiblePositiveKernel, ite_eq_right hb]
    · have hz : independentPositiveKernel F p a (Equiv.refl _) x R S hR hS j k hj hk f q = 0 := by
        unfold independentPositiveKernel
        exact dite_eq_right hs
      simp only [uncappedPositiveKernel, admissiblePositiveKernel, hz, ite_self]
  · change (if (∀ i∈U,a.1 i=h i) ∧ (∀ i∈U,cutCuspHistogram a.2 i=d i) then _ else 0) =
      (if (∀ i∈U,a.1 i=h i) ∧ (∀ i∈U,cutCuspHistogram a.2 i=d i) then _ else 0)
    simp only [ite_eq_right hSel]

/-- All actual labelled allocations at these two original types fold into the
complete joint kernel. The result is pointwise in the same positive length
vector and imposes neither a cut-off nor a root complexity guard. -/
theorem uncapped_joint_kernel_at_fixed_types {n k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ) (g : ℕ)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (x : PositiveLengths (Fintype.card p.Edge))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
    (∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ) × (Fin n→Fin (Fintype.card (Vertex p)+1)),
      if (∀ i∈U,a.1 i=h i) ∧ (∀ i∈U,cutCuspHistogram a.2 i=d i) then
        uncappedPositiveKernel F g p a (Equiv.refl _) x R S hR hS j k hj hk f q
      else 0) =
      let L0 := firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
      let L1 := secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
      (ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 st0
        L0.val L0.property R hR j hj (positiveTest f) /
        wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
          (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val)) *
      ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 st1
        L1.val L1.property S hS k hk (positiveTest q) /
        wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
          (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val))) *
      ENNReal.ofReal (jointKernel P G (twoRootSkeleton p (Equiv.refl _)) U h d g n x.val) := by
  let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
  let T := twoRootSkeleton p (Equiv.refl _)
  let M := max (2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1)
               (2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2)
  have hm0 : 2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1 ≤ M+2 :=
    (le_max_left _ _).trans (Nat.le_add_right _ _)
  have hm1 : 2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2 ≤ M+2 :=
    (le_max_right _ _).trans (Nat.le_add_right _ _)
  dsimp only
  rw [← admissible_joint_kernel_at_fixed_types F p hConn h d g M st0 st1 hm0 hm1 x
    R S hR hS j k hj hk f q]
  apply tsum_congr
  intro a
  exact uncapped_admissible_fixed_root_term F p hConn h d g M hm0 hm1 x R S hR hS j k hj hk f q a

end WP.V5.Stage1.PairKernelFold
