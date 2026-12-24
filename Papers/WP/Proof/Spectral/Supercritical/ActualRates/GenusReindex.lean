import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Tactic

/-! The bounded-density supercritical limit holds along arbitrary genus
sequences once it holds for every genus-indexed cusp sequence. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.SupercriticalActualRates

open Set Filter
open scoped Topology

/-- The linear cusp sequence is an explicit supercritical background. -/
theorem supercritical_linear_cusps_fast :
  Tendsto (fun g : ℕ => (g : ℝ) / Real.sqrt g) atTop atTop := by
  apply (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with g hg
  have hg₀ : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  change Real.sqrt (g : ℝ) = (g : ℝ) / Real.sqrt g
  exact ((div_eq_iff (Real.sqrt_pos.mpr hg₀).ne').mpr
    (by simpa only [pow_two] using (Real.sq_sqrt hg₀.le).symm)).symm

/-- A failure subsequence with strictly increasing genus extends to a
genus-indexed fast-cusp sequence. The unused genera use `n(g)=g`, so
the extension is still bounded-density. -/
theorem supercritical_genus_reindex {α : Type*} [TopologicalSpace α]
    (f : ℕ → ℕ → α) (a : α)
    (indexed : ∀ (n : ℕ → ℕ),
      Tendsto (fun g => (n g : ℝ) / Real.sqrt g) atTop atTop →
      ∀ M : ℝ, 0 < M → (∀ᶠ g in atTop, (n g : ℝ) ≤ M*g) →
      Tendsto (fun g => f g (n g)) atTop (𝓝 a))
    (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop)
    (hfast : Tendsto (fun i => (ns i : ℝ) / Real.sqrt (gs i)) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hbound : ∀ᶠ i in atTop, (ns i : ℝ) ≤ M*(gs i)) :
    Tendsto (fun i => f (gs i) (ns i)) atTop (𝓝 a) := by
  classical
  refine tendsto_def.2 fun s hs => ?_
  by_contra h
  have hbad : ∃ᶠ i in atTop, f (gs i) (ns i) ∉ s := by
    intro hnot
    exact h (hnot.mono fun _ hi => not_not.mp hi)
  have hnext (i : ℕ) : ∃ j, i < j ∧ gs i < gs j ∧ f (gs j) (ns j) ∉ s := by
    obtain ⟨j, hj, hji, hjg⟩ :=
      (hbad.and_eventually ((eventually_gt_atTop i).and (hgs.eventually_gt_atTop (gs i)))).exists
    exact ⟨j, hji, hjg, hj⟩
  let next (i : ℕ) := (hnext i).choose
  let e (k : ℕ) := Nat.rec (motive := fun _ => ℕ) (next 0) (fun _ i => next i) k
  have he : StrictMono e := strictMono_nat_of_lt_succ fun k => (hnext (e k)).choose_spec.1
  let G := gs ∘ e
  have hG : StrictMono G := strictMono_nat_of_lt_succ fun k => (hnext (e k)).choose_spec.2.1
  have hfailure (k : ℕ) : f (G k) (ns (e k)) ∉ s := by
    cases k with
    | zero => exact (hnext 0).choose_spec.2.2
    | succ k => exact (hnext (e k)).choose_spec.2.2
  let n := Function.extend G (ns ∘ e) id
  have hnG k : n (G k) = ns (e k) := hG.injective.extend_apply (ns ∘ e) id k
  have hn : Tendsto (fun g => (n g : ℝ) / Real.sqrt g) atTop atTop := by
    refine tendsto_atTop.2 fun r => ?_
    obtain ⟨k, hk⟩ := eventually_atTop.1 ((hfast.comp he.tendsto_atTop).eventually_ge_atTop r)
    filter_upwards [eventually_ge_atTop (G k), supercritical_linear_cusps_fast.eventually_ge_atTop r] with g hg hbg
    by_cases hGg : g ∈ range G
    · obtain ⟨j,rfl⟩ := hGg
      rw [hnG]
      exact hk j (hG.le_iff_le.mp hg)
    · have hnOff : n g = g := Function.extend_apply' _ _ _ hGg
      rwa [hnOff]
  have hnextBound : ∀ᶠ j in atTop, (n j : ℝ) ≤ max M 1*j := by
    have hb : ∀ᶠ j in atTop, (ns (e j) : ℝ) ≤ M * (gs (e j)) :=
      he.tendsto_atTop.eventually hbound
    obtain ⟨k,hk⟩ := eventually_atTop.1 hb
    filter_upwards [eventually_ge_atTop (G k)] with g hg
    by_cases hGg : g ∈ range G
    · obtain ⟨j,rfl⟩ := hGg
      rw [hnG]
      exact (hk j (hG.le_iff_le.mp hg)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    · have hnOff : n g = g := Function.extend_apply' _ _ _ hGg
      rw [hnOff]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_right _ _)
  have hlim := indexed n hn (max M 1) (hM.trans_le (le_max_left _ _)) hnextBound
  obtain ⟨k,hk⟩ := (((hlim.comp hG.tendsto_atTop).eventually hs)).exists
  change f (G k) (n (G k)) ∈ s at hk
  rw [hnG] at hk
  exact hfailure k hk

end WP.V5.Stage1.SupercriticalActualRates
