import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.FullKernel

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal
universe u v
namespace WP.V5.Stage1.FullPairAdmissible
open WP.External WP.Critical WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.SourceUnbox WP.V5.CutEdgeReindex
open WP.V5.Stage1.FullJointMatching WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.PooledPair
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)
 {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)(g B:ℕ)(x:PositiveLengths r)
 (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
 (f:BorelWindowTest R j)(q:BorelWindowTest S k)

/-- Exact branch split of the complete weighted source inventory. Neither
branch is discarded; proof-indexed branch witnesses have multiplicity one. -/
theorem full_kernel_code_split:
    (∑'p:FullSlotPattern (k1+k2),∑'N:FullMatching D c d p,
      fullAdmissiblePositiveKernel F D c d p N g B x R S hR hS j k hj hk f q)=
    (∑'p:SlotPattern (k1+k2),∑'N:WP.V5.Stage1.JointMatching.NormalMatching D c d p,
      admissiblePositiveKernel F g B p (completeAllocationMatchingEquiv D c d p N).1
        (completeAllocationMatchingEquiv D c d p N).2.1 x R S hR hS j k hj hk f q)+
    (∑'p:EmptyPatternIndex (k1+k2),∑'N:EmptyMatching D c d p.val p.property,
      emptyAdmissiblePositiveKernel F p.val p.property (D.genus c) (D.genus d) N.1 N.2.1
        g B x R S hR hS j k hj hk f q):=by
  let w:AllJointCode (k1:=k1) (k2:=k2) D c d→ℝ≥0∞:=fun a=>
    match a with
    | Sum.inl ⟨p,N⟩=>admissiblePositiveKernel F g B p
        (completeAllocationMatchingEquiv D c d p N).1
        (completeAllocationMatchingEquiv D c d p N).2.1 x R S hR hS j k hj hk f q
    | Sum.inr ⟨p,N⟩=>emptyAdmissiblePositiveKernel F p.val p.property (D.genus c) (D.genus d)
        N.1 N.2.1 g B x R S hR hS j k hj hk f q
  have hw (a:Σp:FullSlotPattern (k1+k2),FullMatching D c d p):
      w (fullCodeAllEquiv D c d a)=
        fullAdmissiblePositiveKernel F D c d a.1 a.2 g B x R S hR hS j k hj hk f q:=by
    rcases a with ⟨p,(⟨⟨hb⟩,N⟩|⟨⟨hb⟩,N⟩)⟩ <;> rfl
  have h:=Equiv.tsum_eq (fullCodeAllEquiv (k1:=k1) (k2:=k2) D c d) w
  simp_rw [hw] at h
  have hs:=h.trans (ENNReal.summable.tsum_sum ENNReal.summable)
  simpa only [ENNReal.tsum_sigma',w] using hs

end WP.V5.Stage1.FullPairAdmissible
