import Papers.WP.Proof.Local.TwoRootKernelFold.Fixed

/-! The actual independent joint kernel is the product of its two actual
root ratios and the full ORIGINAL cut volume product. This is a finite
identity, not a product-limit or covariance assumption. -/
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
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} (F : FibreFamily G)

open WP.Critical WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries
/-- The fixed two-root factorization for one original allocation.
It also applies before any restriction to a planar or stable profile. -/
theorem admissible_fixed_root_allocation_term {n k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1)→ℕ) (g M : ℕ)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (cap0 : 2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤M+2)
    (cap1 : 2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤M+2)
    (x : PositiveLengths (Fintype.card (SlotPattern.Edge p)))
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (a : (Fin (Fintype.card (Vertex p)+1) → ℕ) ×
      (Fin n → Fin (Fintype.card (Vertex p)+1))) :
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
    (if (∀i∈U,a.1 i=h i) ∧ (∀i∈U,cutCuspHistogram a.2 i=d i) then
      admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0)=
    C*(if ((∀i∈U,a.1 i=h i) ∧ (∑i,a.1 i)+Fintype.card (SlotPattern.Edge p)+1=
        g+(Fintype.card (Vertex p)+1)) ∧
        (∀i,WP.Stable ((T.cutData a.1 a.2).genus i) ((T.cutData a.1 a.2).boundaryCount i)) ∧
        (∀i∈U,cutCuspHistogram a.2 i=d i) then
      ENNReal.ofReal ((T.cutData a.1 a.2).volumeProduct G x.val) else 0) := by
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
  change (if (∀i∈U,a.1 i=h i) ∧ (∀i∈U,cutCuspHistogram a.2 i=d i) then
        admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0)=
      C*(if ((∀i∈U,a.1 i=h i) ∧ (∑i,a.1 i)+Fintype.card (SlotPattern.Edge p)+1=
          g+(Fintype.card (Vertex p)+1)) ∧
          (∀i,WP.Stable ((T.cutData a.1 a.2).genus i) ((T.cutData a.1 a.2).boundaryCount i)) ∧
          (∀i∈U,cutCuspHistogram a.2 i=d i) then
        ENNReal.ofReal ((T.cutData a.1 a.2).volumeProduct G x.val) else 0)
  let E:=T.cutData a.1 a.2
  by_cases hsel : (∀i∈U,a.1 i=h i) ∧ (∀i∈U,cutCuspHistogram a.2 i=d i)
  · have hg0:=hsel.1 (selectedRoots p 0) (by simp [U])
    have hg1:=hsel.1 (selectedRoots p 1) (by simp [U])
    have hd0 : cuspCount E (selectedRoots p 0)=d (selectedRoots p 0):=
      (cuspCount_histogram T a.1 a.2 _).trans (hsel.2 _ (by simp [U]))
    have hd1 : cuspCount E (selectedRoots p 1)=d (selectedRoots p 1):=
      (cuspCount_histogram T a.1 a.2 _).trans (hsel.2 _ (by simp [U]))
    by_cases he : (∑i,a.1 i)+Fintype.card (SlotPattern.Edge p)+1=g+(Fintype.card (Vertex p)+1)
    · have hb0 : E.boundaryCount (selectedRoots p 0)=cuspCount E (selectedRoots p 0)+k1:=
        independent_first_boundary_count p (Equiv.refl _) a.1 a.2
      have hb1 : E.boundaryCount (selectedRoots p 1)=cuspCount E (selectedRoots p 1)+k2:=
        independent_second_boundary_count p (Equiv.refl _) a.1 a.2
      have hcap : ∀i : Fin 2,2*a.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i)≤M+2:=by
        intro i
        fin_cases i
        · change 2*a.1 (selectedRoots p 0)+E.boundaryCount (selectedRoots p 0)≤M+2
          rw [hb0,hg0,hd0]
          omega
        · change 2*a.1 (selectedRoots p 1)+E.boundaryCount (selectedRoots p 1)≤M+2
          rw [hb1,hg1,hd1]
          omega
      have had : ((∑i,a.1 i)+Fintype.card (SlotPattern.Edge p)+1=g+(Fintype.card (Vertex p)+1)) ∧
          (∀i : Fin 2,2*a.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i)≤M+2) ∧
          T.Connected:=⟨he,hcap,hConn⟩
      dsimp only [E,T] at had
      rw [ite_eq_left hsel,admissiblePositiveKernel,ite_eq_left had]
      by_cases hs : ∀i,WP.Stable (E.genus i) (E.boundaryCount i)
      · have hgood : ((∀i∈U,a.1 i=h i) ∧ (∑i,a.1 i)+Fintype.card (SlotPattern.Edge p)+1=
            g+(Fintype.card (Vertex p)+1)) ∧
            (∀i,WP.Stable (E.genus i) (E.boundaryCount i)) ∧
            (∀i∈U,cutCuspHistogram a.2 i=d i):=⟨⟨hsel.1,he⟩,hs,hsel.2⟩
        dsimp only [E] at hgood
        rw [ite_eq_left hgood]
        exact independent_kernel_fixed_root_types F p a (Equiv.refl _) x hs
          _ _ _ _ st0 st1 hg0 hd0 hg1 hd1 R S hR hS j k hj hk f q
      · have hn : ¬(((∀i∈U,a.1 i=h i) ∧ (∑i,a.1 i)+Fintype.card (SlotPattern.Edge p)+1=
            g+(Fintype.card (Vertex p)+1)) ∧
            (∀i,WP.Stable (E.genus i) (E.boundaryCount i)) ∧
            (∀i∈U,cutCuspHistogram a.2 i=d i)):=fun hh=>hs hh.2.1
        dsimp only [E] at hn
        dsimp only [E,T] at hs
        simp only [independentPositiveKernel,dite_eq_right hs,ite_eq_right hn,mul_zero]
    · have han : ¬(((∑i,a.1 i)+Fintype.card (SlotPattern.Edge p)+1=g+(Fintype.card (Vertex p)+1)) ∧
          (∀i : Fin 2,2*a.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i)≤M+2) ∧
          T.Connected):=fun hh=>he hh.1
      have hn : ¬(((∀i∈U,a.1 i=h i) ∧ (∑i,a.1 i)+Fintype.card (SlotPattern.Edge p)+1=
            g+(Fintype.card (Vertex p)+1)) ∧
            (∀i,WP.Stable (E.genus i) (E.boundaryCount i)) ∧
            (∀i∈U,cutCuspHistogram a.2 i=d i)):=fun hh=>he hh.1.2
      dsimp only [E,T] at han
      dsimp only [E] at hn
      simp only [ite_eq_left hsel,admissiblePositiveKernel,ite_eq_right han,ite_eq_right hn,mul_zero]
  · have hn : ¬(((∀i∈U,a.1 i=h i) ∧ (∑i,a.1 i)+Fintype.card (SlotPattern.Edge p)+1=
            g+(Fintype.card (Vertex p)+1)) ∧
            (∀i,WP.Stable (E.genus i) (E.boundaryCount i)) ∧
            (∀i∈U,cutCuspHistogram a.2 i=d i)):=fun hh=>hsel ⟨hh.1.1,hh.2.2⟩
    dsimp only [E] at hn
    simp only [ite_eq_right hsel,ite_eq_right hn,mul_zero]

/-- ALL exterior genus/cusp allocations of the actual independent pair
kernel are the SAME complete jointKernel times TWO fixed actual root ratios.
The finite root caps here are the original numeric root-type range, not a
new area/count/variance hypothesis. -/
theorem admissible_joint_kernel_at_fixed_types {n k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1)→ℕ) (g M : ℕ)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (cap0 : 2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤M+2)
    (cap1 : 2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤M+2)
    (x : PositiveLengths (Fintype.card (SlotPattern.Edge p)))
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
      if (∀i∈({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1))),a.1 i=h i) ∧
          (∀i∈({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1))),cutCuspHistogram a.2 i=d i) then
        admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0)=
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
      ENNReal.ofReal (jointKernel P G (twoRootSkeleton p (Equiv.refl _))
        ({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1))) h d g n x.val):=by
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
  have hterm (a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1))) :
      (if (∀i∈U,a.1 i=h i) ∧ (∀i∈U,cutCuspHistogram a.2 i=d i) then
        admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0)=
      C*(if ((∀i∈U,a.1 i=h i) ∧ (∑i,a.1 i)+Fintype.card (SlotPattern.Edge p)+1=
          g+(Fintype.card (Vertex p)+1)) ∧
          (∀i,WP.Stable ((T.cutData a.1 a.2).genus i) ((T.cutData a.1 a.2).boundaryCount i)) ∧
          (∀i∈U,cutCuspHistogram a.2 i=d i) then
        ENNReal.ofReal ((T.cutData a.1 a.2).volumeProduct G x.val) else 0) :=
    admissible_fixed_root_allocation_term F p hConn h d g M st0 st1 cap0 cap1
      x R S hR hS j k hj hk f q a
  change (∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
      if (∀i∈U,a.1 i=h i) ∧ (∀i∈U,cutCuspHistogram a.2 i=d i) then
        admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0)=
      C*ENNReal.ofReal (jointKernel P G T U h d g n x.val)
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left]
  congr 1
  exact original_euler_allocation_tsum T hConn U h d g n x.val

end WP.V5.Stage1.PairKernelFold
