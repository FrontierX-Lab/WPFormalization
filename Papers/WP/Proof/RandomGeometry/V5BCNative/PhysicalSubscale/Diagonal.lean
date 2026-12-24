import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalLabelCutoff.Optimization

/-! Elementary explicit slow diagonal index, used for actual families of
couplings with the SAME marginals. No sequence monotonicity is assumed. -/
noncomputable section
open Filter
namespace WP.V5.Brownian.BC.PhysicalSubscale
open _root_.Classical in
def diagonalIndex (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.findGreatest (fun m => ∀ i ≤ m,N i≤n) n

lemma diagonalIndex_bound (N : ℕ → ℕ) : ∀ᶠ n : ℕ in atTop,N (diagonalIndex N n)≤n := by
  classical
  filter_upwards [eventually_ge_atTop (N 0)] with n hn
  have h0 : ∀ i ≤ 0,N i≤n := by
    intro i hi
    have he : i=0 := by omega
    subst i
    exact hn
  exact (Nat.findGreatest_spec (P := fun m => ∀ i ≤ m,N i≤n) (Nat.zero_le n) h0) _ le_rfl

lemma diagonalIndex_tendsto (N : ℕ → ℕ) : Tendsto (diagonalIndex N) atTop atTop := by
  classical
  refine tendsto_atTop.2 fun m => ?_
  refine eventually_atTop.2 ⟨max m ((Finset.range (m+1)).sup N),fun n hn => ?_⟩
  apply Nat.le_findGreatest ((le_max_left _ _).trans hn)
  intro i hi
  have himem : i ∈ Finset.range (m+1) := Finset.mem_range.mpr (by omega)
  exact (Finset.le_sup (f := N) himem).trans ((le_max_right _ _).trans hn)

end WP.V5.Brownian.BC.PhysicalSubscale
