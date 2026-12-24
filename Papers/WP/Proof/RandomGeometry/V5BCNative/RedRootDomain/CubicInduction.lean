import Papers.WP.Proof.RandomGeometry.V5BCNative.RedRootDomain.SideAngles

/-! Induction along the SAME actual cubic-node parent graph. This is a
proved finite combinatorial helper, not a graph or cell hypothesis supplied
by a classical Source. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem cubicDirected_induction (s : Shape) : ∀ (P : CubicIndex s → Prop),
    (∀ i, nodeAddress s (embedCubicNode s i)=[] → P i) →
    (∀ i z (j : Fin 3), nodeDirected s (embedCubicNode s i) j (embedCubicNode s z) 0 → P i → P z) →
    ∀ i, P i := by
  induction s with
  | nil => intro P h0 hs i; exact Empty.elim i
  | node u l r hl hr =>
    cases u
    intro P h0 hs i
    have hp : P (Sum.inl ()) := h0 _ rfl
    rcases i with i | i | i
    · cases i; exact hp
    · apply hl (fun q => P (Sum.inr (Sum.inl q))) _ _ i
      · intro q hq
        apply hs (Sum.inl ()) (Sum.inr (Sum.inl q)) 1 _ hp
        change nodeDirected (.node () l r) (Sum.inl ()) 1
          (Sum.inr (Sum.inl (embedCubicNode l q))) 0
        exact (nodeDirected_root_left l r () _ 1 0).mpr
          ⟨rfl,rfl,(nodeAddress_eq_nil_iff l _).mp hq⟩
      · intro q z j he hq
        apply hs (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inl z)) j _ hq
        exact (nodeDirected_left_left l r _ _ j 0).mpr he
    · apply hr (fun q => P (Sum.inr (Sum.inr q))) _ _ i
      · intro q hq
        apply hs (Sum.inl ()) (Sum.inr (Sum.inr q)) 2 _ hp
        change nodeDirected (.node () l r) (Sum.inl ()) 2
          (Sum.inr (Sum.inr (embedCubicNode r q))) 0
        exact (nodeDirected_root_right l r () _ 2 0).mpr
          ⟨rfl,rfl,(nodeAddress_eq_nil_iff r _).mp hq⟩
      · intro q z j he hq
        apply hs (Sum.inr (Sum.inr q)) (Sum.inr (Sum.inr z)) j _ hq
        exact (nodeDirected_right_right l r _ _ j 0).mpr he

end WP.V5.Brownian.BC.CyclicReroot
