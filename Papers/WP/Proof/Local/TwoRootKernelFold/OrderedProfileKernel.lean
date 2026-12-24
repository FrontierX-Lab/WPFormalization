import Papers.WP.Proof.Local.TwoRootKernelFold.Joint
import Papers.WP.Proof.Combinatorics.RootedProfile.Ratio

/-! Reindex the actual ordered two-root integrand by its exterior profile. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairKernelFold
open WP.External WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre WP.V5.Spectral
open WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex WP.V5.GenuineChildCut
open WP.V5.BoundaryRelabelProposal.Actual WP.V5.Stage1.CutBoundary
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PositivePairSource WP.V5.Stage1.PairSourceWeight
open WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.PairSigned WP.V5.SignedWP
open WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile
open WP.V5.Stage1.SkeletonSeries

/-- A profile kernel sums exactly the original labelled cusp allocations
among the original Euler-valid full genus vectors of the profile. -/
theorem original_profile_labelled_volume_tsum {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {r q : ℕ} (T : CutSkeleton r q)
    (U : Finset (Fin q)) (h d : Fin q → ℕ) (g n : ℕ)
    (A : Finset (Fin (Finset.univ \ U).card → ℕ)) (x : Fin r → ℝ) :
    (∑' a : (Fin q → ℕ) × (Fin n → Fin q),
      if a.1 ∈ profileGenusFamily r U h g A ∧
        (∀ i, WP.Stable ((T.cutData a.1 a.2).genus i) ((T.cutData a.1 a.2).boundaryCount i)) ∧
        (∀ i ∈ U, cutCuspHistogram a.2 i = d i) then
          ENNReal.ofReal ((T.cutData a.1 a.2).volumeProduct G x) else 0) =
      ENNReal.ofReal (profileKernel P G T U h d g n A x) := by
  let F := profileGenusFamily r U h g A
  have term_nonneg (b : Fin q → ℕ) (c : Fin n → Fin q) :
      0 ≤ (if (∀ i, WP.Stable ((T.cutData b c).genus i) ((T.cutData b c).boundaryCount i)) ∧
        (∀ i ∈ U, cutCuspHistogram c i = d i) then (T.cutData b c).volumeProduct G x else 0) := by
    split
    · unfold MulticurveCutData.volumeProduct
      exact Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
    · exact le_rfl
  rw [ENNReal.tsum_prod']
  change (∑' b : Fin q → ℕ, ∑' c : Fin n → Fin q,
    if b ∈ F ∧
      (∀ i, WP.Stable ((T.cutData b c).genus i) ((T.cutData b c).boundaryCount i)) ∧
      (∀ i ∈ U, cutCuspHistogram c i = d i) then
        ENNReal.ofReal ((T.cutData b c).volumeProduct G x) else 0) = _
  rw [tsum_eq_sum (s := F) (fun b hb => by simp only [hb, false_and, ite_false, tsum_zero])]
  unfold profileKernel
  apply Eq.trans _ (ENNReal.ofReal_sum_of_nonneg
    (fun b _ => Finset.sum_nonneg (fun c _ => term_nonneg b c))).symm
  apply Finset.sum_congr rfl
  intro b hb
  simp only [hb, true_and, tsum_fintype]
  rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => term_nonneg b c)]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> simp

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} (F : FibreFamily G)

/-- Select an original exterior genus profile in the physical ordered pair.
The same two root fractions factor out and the remaining kernel is the
literal classified genus and cusp volume sum. -/
theorem admissible_profile_joint_kernel_at_fixed_types {n k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1)→ℕ) (g M : ℕ)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (cap0 : 2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤M+2)
    (cap1 : 2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤M+2)
    (x : PositiveLengths (Fintype.card (SlotPattern.Edge p)))
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (A : Finset (Fin (Finset.univ \
      ({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1)))).card → ℕ))
    (hA : ∀ a ∈ A, (∑ j,a j) = g -
      genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1)
        {selectedRoots p 0,selectedRoots p 1} h) :
    let U : Finset _ := {selectedRoots p 0,selectedRoots p 1}
    (∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
      if outsideGenus U a.1 ∈ A then
        if (∀i∈({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1))),a.1 i=h i) ∧
          (∀i∈({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1))),cutCuspHistogram a.2 i=d i) then
        admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0
      else 0)=
      let L0:=firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
      let L1:=secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
      (ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 st0
        L0.val L0.property R hR j hj (positiveTest f) /
        wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
          (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val))*
      ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 st1
        L1.val L1.property S hS k hk (positiveTest q) /
        wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
          (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val)))*
      ENNReal.ofReal (profileKernel P G (twoRootSkeleton p (Equiv.refl _)) U h d g n A x.val) := by
  let T:=twoRootSkeleton p (Equiv.refl (Fin (Fintype.card (SlotPattern.Edge p))))
  let U : Finset (Fin (Fintype.card (Vertex p)+1)):=({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1)))
  let L0:=firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
  let L1:=secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
  let C : ℝ≥0∞:=ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 st0
        L0.val L0.property R hR j hj (positiveTest f) /
        wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
          (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val))*
      ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 st1
        L1.val L1.property S hS k hk (positiveTest q) /
        wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
          (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val))
  change (∑' a : (Fin (Fintype.card (Vertex p)+1) → ℕ) ×
      (Fin n → Fin (Fintype.card (Vertex p)+1)),
    if outsideGenus U a.1 ∈ A then
      if (∀ i ∈ U, a.1 i = h i) ∧ (∀ i ∈ U, cutCuspHistogram a.2 i = d i) then
        admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q
      else 0
    else 0) = C * ENNReal.ofReal (profileKernel P G T U h d g n A x.val)
  rw [← original_profile_labelled_volume_tsum T U h d g n A x.val, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro a
  let Gd := profileGenusFamily (Fintype.card p.Edge) U h g A
  have hGenus := profileGenusFamily_exact T hConn U h g A hA a.1
  by_cases ha : outsideGenus U a.1 ∈ A
  · rw [ite_eq_left ha]
    have hTerm := admissible_fixed_root_allocation_term F p hConn h d g M st0 st1 cap0 cap1
      x R S hR hS j k hj hk f q a
    change (if (∀ i ∈ U, a.1 i = h i) ∧ (∀ i ∈ U, cutCuspHistogram a.2 i = d i) then
        admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0) =
      C * (if ((∀ i ∈ U, a.1 i = h i) ∧ (∑ i,a.1 i)+Fintype.card p.Edge+1 =
          g+(Fintype.card (Vertex p)+1)) ∧
        (∀ i, WP.Stable ((T.cutData a.1 a.2).genus i) ((T.cutData a.1 a.2).boundaryCount i)) ∧
        (∀ i ∈ U, cutCuspHistogram a.2 i = d i) then
          ENNReal.ofReal ((T.cutData a.1 a.2).volumeProduct G x.val) else 0) at hTerm
    have hEquiv : a.1 ∈ Gd ↔
        (∀ i ∈ U, a.1 i = h i) ∧ (∑ i,a.1 i)+Fintype.card p.Edge+1 =
          g+(Fintype.card (Vertex p)+1) := by
      simpa only [Gd,ha,and_true] using hGenus
    rw [hTerm]
    exact congrArg (fun z : ℝ≥0∞ => C*z)
      (ite_congr (propext (and_congr hEquiv.symm Iff.rfl)) (fun _ => rfl) (fun _ => rfl))
  · have hNone : a.1 ∉ Gd := fun h => ha (hGenus.mp h).2.2
    simp only [Gd] at hNone
    simp only [ha,hNone,false_and,ite_false,mul_zero]

end WP.V5.Stage1.PairKernelFold
