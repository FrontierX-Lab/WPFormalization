import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLimitSteps

/-! Lift an actual shortest graph walk to a chain in a second metric.
Different representatives may be needed for consecutive edges. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison

variable {A V X : Type*} [PseudoMetricSpace X] {P : A → X} {K : Set A} {r : ℝ}
  {s t u : A} {G : SimpleGraph V}

private theorem singleton_chain (hs : s ∈ K) : SmallChain P K r s s :=
  ⟨0, fun _ => s, rfl, rfl, fun _ _ => hs, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

private theorem prepend_chain (hs : s ∈ K) (h : dist (P s) (P t) < r)
    (ch : SmallChain P K r t u) : SmallChain P K r s u := by
  obtain ⟨n, g, h₀, hn, hK, hg⟩ := ch
  let f : ℕ → A := fun i => Nat.casesOn i s g
  refine ⟨n + 1, f, rfl, hn, ?_, ?_⟩
  · rintro (_ | i) hi
    · exact hs
    · exact hK i (Nat.le_of_succ_le_succ hi)
  rintro (_ | i) hi
  · change dist (P s) (P (g 0)) < r
    rwa [h₀]
  exact hg i (Nat.lt_of_succ_lt_succ hi)

private theorem lift_walk {x y : V} (root : V) (N : ℕ) (R : A → V → Prop)
    (hK : ∀ a v, R a v → G.dist root v ≤ N → a ∈ K)
    (hsame : ∀ a b v, R a v → R b v → dist (P a) (P b) < r)
    (hedge : ∀ x y, G.Adj x y → ∃ a b, R a x ∧ R b y ∧ dist (P a) (P b) < r)
    (w : G.Walk x y) (hw : G.dist root x + w.length ≤ N) (hs : R s x) (ht : R t y) :
    SmallChain P K r s t := by
  induction w generalizing s with
  | nil =>
    have h := (Nat.le_add_right _ _).trans hw
    exact prepend_chain (hK _ _ hs h) (hsame _ _ _ hs ht)
      (singleton_chain (hK _ _ ht h))
  | @cons x y z hadj w ih =>
    obtain ⟨a, b, ha, hb, he⟩ := hedge x y hadj
    have h := (Nat.le_add_right _ _).trans hw
    have hj := hadj.reachable.dist_triangle_right root
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at hj
    rw [SimpleGraph.Walk.length_cons] at hw
    exact prepend_chain (hK _ _ hs h) (hsame _ _ _ hs ha)
      (prepend_chain (hK _ _ ha h) he (ih (by omega) hb ht))

theorem chain_of_graph {x y : V} (hc : G.Connected) (R : A → V → Prop)
    (hK : ∀ a v, R a v → G.dist x v ≤ G.dist x y → a ∈ K)
    (hsame : ∀ a b v, R a v → R b v → dist (P a) (P b) < r)
    (hedge : ∀ x y, G.Adj x y → ∃ a b, R a x ∧ R b y ∧ dist (P a) (P b) < r)
    (hs : R s x) (ht : R t y) : SmallChain P K r s t := by
  obtain ⟨w, he⟩ := hc.exists_walk_length_eq_dist x y
  exact lift_walk x _ R hK hsame hedge w (by rw [SimpleGraph.dist_self, he, zero_add]) hs ht

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
