import Papers.WP.Proof.Spectral.Huang.ActualS2CurrentJoin.Profiles
import Papers.WP.Proof.Spectral.Huang.ActualPairS2.Aggregate

/-! Exact literal identification of the actual finite-type cut density
with the already proved numerical S2 density. Normalization is explicit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.AHS2CurrentJoin
open WP WP.External WP.Critical WP.V5.Spectral WP.V5.Local
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.SourceSlotRealization
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairSourceWeight
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries WP.V5.AHJointAllocation
open WP.V5.OrbitalS2 WP.V5.OrbitalLeadingPair WP.V5.Stage1.TwoRootWeighted WP.V5.Stage1.TwoRootLeading
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  (M:HuangBorderedModuliFamily.{u,v,w} G)

/-- The exact actual AH cut term, including ONE independent-edge
Jacobian, equals the SAME numerical density times its parent WP volume.
Only the parent's ordinary positive volume is needed for cancellation. -/
theorem type_kernel_jacobian_eq_density {g n m k1 k2:ℕ}
    (p:SlotPattern (k1+k2)) (hp:(twoRootSkeleton p (Equiv.refl _)).Connected)
    (t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)))
    (st0:Stable (t.1 0).val ((t.2 0).val+k1))
    (st1:Stable (t.1 1).val ((t.2 1).val+k2))
    (cap0:2*(t.1 0).val+(t.2 0).val+k1≤ m+2)
    (cap1:2*(t.1 1).val+(t.2 1).val+k2≤ m+2)
    (hv:0<cuspVolume G g n) (f:ℝ→ℝ) (T:ℝ) (hfn:∀z,0≤f z)
    (x:PositiveLengths (Fintype.card p.Edge)):
    typeKernel M g m (n:=n) p t x f f T T*∏i,ENNReal.ofReal (x.val i)=
      ENNReal.ofReal (actualDensity M p (t.1 0).val (t.1 1).val (t.2 0).val (t.2 1).val
        st0 st1 f T g n x*cuspVolume G g n):=by
  have h10:selectedRoots p 1≠selectedRoots p 0:=by
    intro hh
    exact (by decide:(1:Fin 2)≠0) ((selectedRoots_injective p) hh)
  let h:=fun v:Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.1 0).val else (t.1 1).val
  let d:=fun v:Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.2 0).val else (t.2 1).val
  have hh:∀i∈roots p,h i=rootProfile p (t.1 0).val (t.1 1).val i:=by
    intro i hi
    simp only [roots,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> simp only [h,ite_true,ite_eq_right h10,rootProfile_first,rootProfile_second]
  have hd:∀i∈roots p,d i=rootProfile p (t.2 0).val (t.2 1).val i:=by
    intro i hi
    simp only [roots,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> simp only [d,ite_true,ite_eq_right h10,rootProfile_first,rootProfile_second]
  have hK:=joint_kernel_profiles_congr G (twoRootSkeleton p (Equiv.refl _)) hp (roots p)
    h (rootProfile p (t.1 0).val (t.1 1).val) d (rootProfile p (t.2 0).val (t.2 1).val)
    hh hd g n x.val
  have hs:Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
      Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧
      2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤ m+2 ∧
      2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤ m+2:=by
    simpa only [h,d,ite_true,ite_eq_right h10] using ⟨st0,st1,cap0,cap1⟩
  have hid:positiveLengthEquiv (Equiv.refl _).symm x=x:=by apply Subtype.ext;rfl
  have hA0:=actual_average_nonnegative M _ _ _ st0 (firstSourceLengths p x).val f T hfn
  have hA1:=actual_average_nonnegative M _ _ _ st1 (secondSourceLengths p x).val f T hfn
  have hJ:0≤∏i,x.val i:=Finset.prod_nonneg (fun i _=>(x.property i).le)
  have hJJ:(∏i,ENNReal.ofReal (x.val i))=ENNReal.ofReal (∏i,x.val i):=
    (ENNReal.ofReal_prod_of_nonneg (fun i _=>(x.property i).le)).symm
  unfold typeKernel
  dsimp only
  rw [dite_eq_left hs]
  change ENNReal.ofReal (huangCarrierFibre G M (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 _
      (firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)).val f T)*
    ENNReal.ofReal (huangCarrierFibre G M (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 _
      (secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)).val f T)*
    ENNReal.ofReal (jointKernel P G (twoRootSkeleton p (Equiv.refl _)) (roots p) h d g n x.val)*_=_
  rw [hK,hid]
  simp only [h,d,ite_true,ite_eq_right h10]
  rw [hJJ]
  rw [←ENNReal.ofReal_mul hA0]
  let a0:=huangCarrierFibre G M (t.1 0).val (t.2 0).val k1 st0 (firstSourceLengths p x).val f T
  let a1:=huangCarrierFibre G M (t.1 1).val (t.2 1).val k2 st1 (secondSourceLengths p x).val f T
  let K:=jointKernel P G (twoRootSkeleton p (Equiv.refl _)) (roots p)
    (rootProfile p (t.1 0).val (t.1 1).val) (rootProfile p (t.2 0).val (t.2 1).val) g n x.val
  change ENNReal.ofReal (a0*a1)*ENNReal.ofReal K*ENNReal.ofReal (∏i,x.val i)=_
  calc
    _=ENNReal.ofReal ((a0*a1)*(∏i,x.val i))*ENNReal.ofReal K:=by
      rw [ENNReal.ofReal_mul (mul_nonneg hA0 hA1)]
      ac_rfl
    _=ENNReal.ofReal ((a0*a1)*(∏i,x.val i)*K):=
      (ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hA0 hA1) hJ)).symm
    _=_:=by
      congr 1
      unfold actualDensity actualRootWeight
      change (a0*a1)*(∏i,x.val i)*K=(a0*a1)*(∏i,x.val i)*(K/cuspVolume G g n)*cuspVolume G g n
      rw [mul_assoc (a0*a1*(∏i,x.val i)) (K/cuspVolume G g n) (cuspVolume G g n),
        div_mul_cancel₀ _ hv.ne']

end WP.V5.AHS2CurrentJoin
