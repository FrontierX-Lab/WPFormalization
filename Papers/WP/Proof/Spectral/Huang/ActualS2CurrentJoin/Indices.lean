import Papers.WP.Proof.Spectral.Huang.ActualS2CurrentJoin.ProfileBound

/-! Exact reindexing of the six inherited root coordinates. Every weight
is preserved: no cardinality majorant is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.AHS2CurrentJoin

theorem sum_two_root_arrays {α β:Type*} [Fintype α] [AddCommMonoid β]
    (v:((Fin 2→α)×(Fin 2→α))→β):
    (∑t,v t)=∑h0,∑h1,∑a0,∑a1,v (![h0,h1],![a0,a1]):=by
  simpa only [Fintype.sum_prod_type, Equiv.prodCongr_symm, Equiv.prodCongr_apply, finTwoArrowEquiv_symm_apply, Prod.map] using
    (((finTwoArrowEquiv α).prodCongr (finTwoArrowEquiv α)).symm.sum_comp v).symm

/-- Two original slot orders and the two genus/cusp arrays are exactly
TWO profile pairs and TWO ordered genus coordinates. -/
theorem six_root_coordinates_sum {β:Type*} [AddCommMonoid β] (K:ℕ)
    (v:ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→β):
    (∑k0∈Finset.range K,∑k1∈Finset.range K,
      ∑t:(Fin 2→Fin K)×(Fin 2→Fin K),
        v k0 k1 (t.1 0).val (t.1 1).val (t.2 0).val (t.2 1).val)=
    ∑q0∈(Finset.range K).product (Finset.range K),
      ∑q1∈(Finset.range K).product (Finset.range K),
        ∑z0:Fin K,∑z1:Fin K,v q0.2 q1.2 z0.val z1.val q0.1 q1.1:=by
  simp_rw [sum_two_root_arrays]
  have hprod (s t:Finset ℕ) (f:ℕ×ℕ→β):
      (∑q∈s.product t,f q)=∑a∈s,∑b∈t,f (a,b):=Finset.sum_product s t f
  simp_rw [hprod]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  simp_rw [Finset.sum_range]
  conv_lhs => enter [2,k0,2,k1,2,h0]; rw [Finset.sum_comm]
  conv_lhs => enter [2,k0,2,k1]; rw [Finset.sum_comm]
  conv_lhs => enter [2,k0]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2,a0,2,k0,2,k1,2,h0]; rw [Finset.sum_comm]
  conv_lhs => enter [2,a0,2,k0,2,k1]; rw [Finset.sum_comm]
  conv_lhs => enter [2,a0,2,k0]; rw [Finset.sum_comm]


end WP.V5.AHS2CurrentJoin
