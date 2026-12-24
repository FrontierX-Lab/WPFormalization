import Papers.WP.Proof.Local.TwoRootKernelFold.EmptyOrderedKernel

/-! The original empty-complement contribution at diverging genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open Filter MeasureTheory
open scoped BigOperators Classical Topology

namespace WP.V5.Stage1.PairKernelFold

open WP.External WP.Critical WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre
open WP.V5.GenuineChildCut WP.V5.SourceUnbox WP.V5.Stage1.FullJointMatching
open WP.V5.Stage1.PairTypedSigned WP.V5.Stage1.PairTypedOuter WP.V5.Stage1.PairTypedEdges

/-- At fixed ordered root genera and slot degrees no original empty
complement survives large genus. The threshold is uniform in all actual
empty patterns, physical lengths, cusp allocations and signed tests. -/
theorem original_empty_ordered_series_eventually_zero {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} (F : FibreFamily G)
    (k1 k2 : ℕ) (tg ta : Fin 2 → ℕ) (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    ∀ᶠ i in atTop, ∀ p : EmptyPatternIndex (k1+k2),
      ∀ x : PositiveLengths (Fintype.card (EmptyPair p.val)),
      (∑' t : EmptyInner (ns i),
        printedSignedTerm F (gs i) (ns i) k1 k2 tg ta R S hR hS j k hj hk f q
          (.inr ⟨p,t⟩) x) = 0 := by
  filter_upwards [hg.eventually_ge_atTop (tg 0 + tg 1 + k1 + k2 + 1)] with i hgi
  intro p x
  have hCard := Fintype.card_congr
    (emptyGermSlotEquiv p.val p.property (Equiv.refl (Fin (Fintype.card (EmptyPair p.val)))))
  simp only [Fintype.card_prod, Fintype.card_fin] at hCard
  have hEuler : ¬ (tg 0 + tg 1) + Fintype.card (EmptyPair p.val) + 1 = gs i + 2 := by
    omega
  rw [printed_signed_empty_density F p (gs i) (ns i) tg ta x R S hR hS j k hj hk f q]
  split
  · rename_i h
    exact (hEuler h.2.2.2).elim
  · rfl

end WP.V5.Stage1.PairKernelFold
