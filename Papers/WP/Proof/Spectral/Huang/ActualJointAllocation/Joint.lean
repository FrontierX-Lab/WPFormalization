import Papers.WP.Proof.Spectral.Huang.ActualJointAllocation.Fixed

/-! ALL original labelled cusp and exterior genus allocations are the
existing full jointKernel. Only the actual fixed AH root averages factor
out. This supplies the literal numerical dictionary needed by S2. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.AHJointAllocation
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.CutEdgeReindex
open WP.V5.Stage1.PositivePairSource WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PairKernelFold
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries WP.V5.AHJointKernel
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- Exact full cusp-antidiagonal/genus sum at fixed TWO actual root
types. The ordinary jointKernel includes every outside WP mass, and the
two factors here are the actual AH normalized WP averages on ONE vector. -/
theorem fixed_types_actual_joint_kernel {n k1 k2:ℕ} (p:SlotPattern (k1+k2))
    (hConn:(twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d:Fin (Fintype.card (Vertex p)+1)→ℕ) (g m:ℕ)
    (st0:WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1:WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (cap0:2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤ m+2)
    (cap1:2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤ m+2)
    (x:PositiveLengths (Fintype.card (SlotPattern.Edge p)))
    (f q:ℝ→ℝ) (T S B C:ℝ) (hf:HuangTest f T B) (hq:HuangTest q S C)
    (hfn:∀t,0≤f t) (hqn:∀t,0≤q t):
    (∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
      if (∀i∈({selectedRoots p 0,selectedRoots p 1}:Finset (Fin (Fintype.card (Vertex p)+1))),a.1 i=h i) ∧
          (∀i∈({selectedRoots p 0,selectedRoots p 1}:Finset (Fin (Fintype.card (Vertex p)+1))),cutCuspHistogram a.2 i=d i) then
        admissibleOrbitalKernel M g m p a (Equiv.refl _) x f q T S else 0)=
      (ENNReal.ofReal (huangCarrierFibre G M (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 st0
        (firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)).val f T)*
      ENNReal.ofReal (huangCarrierFibre G M (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 st1
        (secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)).val q S))*
      ENNReal.ofReal (jointKernel P G (twoRootSkeleton p (Equiv.refl _))
        ({selectedRoots p 0,selectedRoots p 1}:Finset (Fin (Fintype.card (Vertex p)+1))) h d g n x.val):=by
  let S2:=twoRootSkeleton p (Equiv.refl (Fin (Fintype.card (SlotPattern.Edge p))))
  let U:Finset (Fin (Fintype.card (Vertex p)+1)):={selectedRoots p 0,selectedRoots p 1}
  let A0:=huangCarrierFibre G M (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 st0
    (firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)).val f T
  let A1:=huangCarrierFibre G M (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 st1
    (secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)).val q S
  let K:ℝ≥0∞:=ENNReal.ofReal A0*ENNReal.ofReal A1
  have hk:=connected_root_degrees_pos p hConn
  have hterm(a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1))):
      (if (∀i∈U,a.1 i=h i) ∧ (∀i∈U,cutCuspHistogram a.2 i=d i) then
        admissibleOrbitalKernel M g m p a (Equiv.refl _) x f q T S else 0)=
      K*(if ((∀i∈U,a.1 i=h i) ∧ (∑i,a.1 i)+Fintype.card (SlotPattern.Edge p)+1=
          g+(Fintype.card (Vertex p)+1)) ∧
          (∀i,WP.Stable ((S2.cutData a.1 a.2).genus i) ((S2.cutData a.1 a.2).boundaryCount i)) ∧
          (∀i∈U,cutCuspHistogram a.2 i=d i) then
        ENNReal.ofReal ((S2.cutData a.1 a.2).volumeProduct G x.val) else 0):=by
    let E:=S2.cutData a.1 a.2
    by_cases hsel:(∀i∈U,a.1 i=h i) ∧ (∀i∈U,cutCuspHistogram a.2 i=d i)
    · have hg0:=hsel.1 (selectedRoots p 0) (by simp [U])
      have hg1:=hsel.1 (selectedRoots p 1) (by simp [U])
      have hd0:cuspCount E (selectedRoots p 0)=d (selectedRoots p 0):=
        (cuspCount_histogram S2 a.1 a.2 _).trans (hsel.2 _ (by simp [U]))
      have hd1:cuspCount E (selectedRoots p 1)=d (selectedRoots p 1):=
        (cuspCount_histogram S2 a.1 a.2 _).trans (hsel.2 _ (by simp [U]))
      by_cases he:(∑i,a.1 i)+Fintype.card (SlotPattern.Edge p)+1=g+(Fintype.card (Vertex p)+1)
      · have hb0:E.boundaryCount (selectedRoots p 0)=cuspCount E (selectedRoots p 0)+k1:=
          independent_first_boundary_count p (Equiv.refl _) a.1 a.2
        have hb1:E.boundaryCount (selectedRoots p 1)=cuspCount E (selectedRoots p 1)+k2:=
          independent_second_boundary_count p (Equiv.refl _) a.1 a.2
        have hcap:∀i:Fin 2,2*a.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i)≤ m+2:=by
          intro i
          fin_cases i
          · change 2*a.1 (selectedRoots p 0)+E.boundaryCount (selectedRoots p 0)≤ m+2
            rw [hb0,hg0,hd0]
            omega
          · change 2*a.1 (selectedRoots p 1)+E.boundaryCount (selectedRoots p 1)≤ m+2
            rw [hb1,hg1,hd1]
            omega
        have had:((∑i,a.1 i)+Fintype.card (SlotPattern.Edge p)+1=g+(Fintype.card (Vertex p)+1)) ∧
            (∀i:Fin 2,2*a.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i)≤ m+2) ∧S2.Connected:=
          ⟨he,hcap,hConn⟩
        dsimp only [E,S2] at had
        rw [ite_eq_left hsel,admissibleOrbitalKernel,ite_eq_left had]
        by_cases hs:∀i,WP.Stable (E.genus i) (E.boundaryCount i)
        · have hgood:((∀i∈U,a.1 i=h i) ∧ (∑i,a.1 i)+Fintype.card (SlotPattern.Edge p)+1=
              g+(Fintype.card (Vertex p)+1)) ∧
              (∀i,WP.Stable (E.genus i) (E.boundaryCount i)) ∧
              (∀i∈U,cutCuspHistogram a.2 i=d i):=⟨⟨hsel.1,he⟩,hs,hsel.2⟩
          dsimp only [E] at hgood
          rw [ite_eq_left hgood]
          exact independent_orbital_fixed_types W0 Slices M N p a (Equiv.refl _) x hs
            _ _ _ _ st0 st1 hk.1 hk.2 hg0 hd0 hg1 hd1 f q T S B C hf hq hfn hqn
        · have hn:¬(((∀i∈U,a.1 i=h i) ∧ (∑i,a.1 i)+Fintype.card (SlotPattern.Edge p)+1=
              g+(Fintype.card (Vertex p)+1)) ∧
              (∀i,WP.Stable (E.genus i) (E.boundaryCount i)) ∧
              (∀i∈U,cutCuspHistogram a.2 i=d i)):=fun hh=>hs hh.2.1
          dsimp only [E] at hn
          dsimp only [E,S2] at hs
          simp only [independentOrbitalKernel,dite_eq_right hs,ite_eq_right hn,mul_zero]
      · have han:¬(((∑i,a.1 i)+Fintype.card (SlotPattern.Edge p)+1=g+(Fintype.card (Vertex p)+1)) ∧
            (∀i:Fin 2,2*a.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i)≤ m+2) ∧S2.Connected):=
          fun hh=>he hh.1
        have hn:¬(((∀i∈U,a.1 i=h i) ∧ (∑i,a.1 i)+Fintype.card (SlotPattern.Edge p)+1=
              g+(Fintype.card (Vertex p)+1)) ∧
              (∀i,WP.Stable (E.genus i) (E.boundaryCount i)) ∧
              (∀i∈U,cutCuspHistogram a.2 i=d i)):=fun hh=>he hh.1.2
        dsimp only [E,S2] at han
        dsimp only [E] at hn
        simp only [ite_eq_left hsel,admissibleOrbitalKernel,ite_eq_right han,ite_eq_right hn,mul_zero]
    · have hn:¬(((∀i∈U,a.1 i=h i) ∧ (∑i,a.1 i)+Fintype.card (SlotPattern.Edge p)+1=
              g+(Fintype.card (Vertex p)+1)) ∧
              (∀i,WP.Stable (E.genus i) (E.boundaryCount i)) ∧
              (∀i∈U,cutCuspHistogram a.2 i=d i)):=fun hh=>hsel ⟨hh.1.1,hh.2.2⟩
      dsimp only [E] at hn
      simp only [ite_eq_right hsel,ite_eq_right hn,mul_zero]
  change (∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
      if (∀i∈U,a.1 i=h i) ∧ (∀i∈U,cutCuspHistogram a.2 i=d i) then
        admissibleOrbitalKernel M g m p a (Equiv.refl _) x f q T S else 0)=
      K*ENNReal.ofReal (jointKernel P G S2 U h d g n x.val)
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left]
  congr 1
  exact original_euler_allocation_tsum S2 hConn U h d g n x.val

end WP.V5.AHJointAllocation
