import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealPureIdentification
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealGeometricPsiSymmetry

/-! The signed geometric field reads the original marked classes in any ordering. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint


open Classical in
theorem geometricPsi_reindexed {g n : ℕ} (d : Fin n → ℤ) {e : List ℤ}
    (he : e.Perm (List.ofFn d)) :
    geometricPsi g e =
      if h : WP.Stable g n ∧ (∀ j, 0 ≤ d j) ∧ ∑ j, d j = 3 * (g : ℤ) - 3 + n then
        actualIntegral h.1
          (@markedProduct n (Carrier h.1) (ring h.1) (marked h.1) (fun i => (d i).toNat))
      else 0 := by
  rw [geometricPsi_symmetry g _ _ he]
  split
  next h =>
    rw [geometricPsi_integral h.1, List.map_ofFn]
    have hc : Int.ofNat ∘ (fun i => (d i).toNat) = d :=
      funext fun i => Int.toNat_of_nonneg (h.2.1 i)
    rw [hc]
  next h =>
    apply geometricPsi_vanish
    rw [List.length_ofFn, List.sum_ofFn]
    by_cases hs : WP.Stable g n
    · by_cases hp : ∀ i, 0 ≤ d i
      · exact Or.inr (Or.inr (fun hd => h ⟨hs, hp, hd⟩))
      push Not at hp
      obtain ⟨i, hi⟩ := hp
      exact Or.inr (Or.inl ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩)
    exact Or.inl hs

theorem geometricPsi_reindexed_top {g n : ℕ} (hs : WP.Stable g n) (d : Fin n → ℕ)
    (ht : ∑ j, d j = WP.dimension g n) {e : List ℤ}
    (he : e.Perm ((List.ofFn d).map Int.ofNat)) :
    geometricPsi g e =
      actualIntegral hs (@markedProduct n (Carrier hs) (ring hs) (marked hs) d) := by
  rw [List.map_ofFn] at he
  rw [geometricPsi_reindexed _ he, dite_eq_left]
  · rfl
  refine ⟨hs, fun _ => Int.natCast_nonneg _, ?_⟩
  change ∑ j, (d j : ℤ) = _
  rw [← Nat.cast_sum, ht]
  unfold WP.Stable at hs
  unfold WP.dimension
  omega

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
