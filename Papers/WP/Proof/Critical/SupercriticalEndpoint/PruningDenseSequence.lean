import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic

/-! A genus-indexed dense-regime limit also holds along every dense
sequence of genus and cusp counts. -/

noncomputable section
set_option autoImplicit false

open Filter Set
open scoped ENNReal Topology

namespace WP.V5.EndpointCuts

/-- Extract a strictly increasing genus subsequence from any proposed
counterexample and extend its cusp counts by `g²` at unused genera. -/
theorem dense_tendsto_zero_of_genus_indexed (f : ℕ → ℕ → ℝ≥0∞)
    (hgenus : ∀ n : ℕ → ℕ,
      Tendsto (fun g => (n g : ℝ) / g) atTop atTop →
      Tendsto (fun g => f g (n g)) atTop (𝓝 0))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / gs i) atTop atTop) :
    Tendsto (fun i => f (gs i) (ns i)) atTop (𝓝 0) := by
  classical
  refine tendsto_order.2 ⟨fun a ha => (not_lt_of_ge (show 0 ≤ a from zero_le) ha).elim,
    fun b hb => ?_⟩
  by_contra hb'
  have hfreq : ∃ᶠ i in atTop, b ≤ f (gs i) (ns i) := by
    simpa only [Filter.Frequently, not_le] using hb'
  have hnext (i : ℕ) : ∃ j, i < j ∧ gs i < gs j ∧ b ≤ f (gs j) (ns j) := by
    obtain ⟨j, hbad, hji, hjg⟩ :=
      (hfreq.and_eventually ((eventually_gt_atTop i).and (hg.eventually_gt_atTop (gs i)))).exists
    exact ⟨j, hji, hjg, hbad⟩
  let next (i : ℕ) := (hnext i).choose
  let e (k : ℕ) := Nat.rec (motive := fun _ => ℕ) (next 0) (fun _ i => next i) k
  have he : StrictMono e := strictMono_nat_of_lt_succ fun k => (hnext (e k)).choose_spec.1
  let G := gs ∘ e
  have hG : StrictMono G := strictMono_nat_of_lt_succ fun k => (hnext (e k)).choose_spec.2.1
  have hbad (k : ℕ) : b ≤ f (G k) (ns (e k)) := by
    cases k with
    | zero => exact (hnext 0).choose_spec.2.2
    | succ k => exact (hnext (e k)).choose_spec.2.2
  let n (g : ℕ) := if h : g ∈ range G then ns (e h.choose) else g ^ 2
  have hnG (k : ℕ) : n (G k) = ns (e k) := by
    have hk : G k ∈ range G := mem_range_self k
    simp only [n, dite_eq_left hk, hG.injective hk.choose_spec]
  have hn : Tendsto (fun g => (n g : ℝ) / g) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    obtain ⟨k, hk⟩ := eventually_atTop.1 ((hd.comp he.tendsto_atTop).eventually_ge_atTop a)
    filter_upwards [eventually_ge_atTop (G k), eventually_ge_atTop (1 : ℕ),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with g hkg hg₁ hga
    by_cases hg' : g ∈ range G
    · obtain ⟨j, rfl⟩ := hg'
      rw [hnG]
      exact hk j (hG.le_iff_le.mp hkg)
    · have hg₀ : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
      simpa only [n, dite_eq_right hg', pow_two, Nat.cast_mul, mul_div_cancel_right₀ _ hg₀]
        using hga
  obtain ⟨k, hk⟩ := ((hgenus n hn).comp hG.tendsto_atTop).eventually_lt_const hb |>.exists
  exact (not_lt_of_ge (hbad k)) (by simpa only [Function.comp_apply, hnG] using hk)

end WP.V5.EndpointCuts
