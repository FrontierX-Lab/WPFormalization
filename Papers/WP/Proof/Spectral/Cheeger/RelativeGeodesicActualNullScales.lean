import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Monotone.Basic

/-! One sequence of null disk scales meets every finite family of
bounds imposed by the essential endpoint motion at each time. -/

noncomputable section
set_option autoImplicit false
open Filter Set
open scoped Topology

namespace WP.Spectral.RelativeGeodesic

/-- The first source radius has unit scale. All later scales may meet
arbitrary per-stage positive finite requirements and tend to zero. -/
theorem exists_antitone_null_disk_scales {ι : Type*} [Fintype ι]
    (bound : ℕ → ι → ℝ) (hBound : ∀ k i, 0 < bound k i) :
    ∃ u : ℕ → Icc (0 : ℝ) 1, (u 0).val = 1 ∧ (∀ k, 0 < (u k).val) ∧
      Antitone (fun k => (u k).val) ∧ Tendsto (fun k => (u k).val) atTop (𝓝 0) ∧
      ∀ k i, (u (k+1)).val ≤ bound k i := by
  classical
  have hMin (k : ℕ) (s : Finset ι) : ∃ d : ℝ, 0 < d ∧ ∀ i ∈ s, d ≤ bound k i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨d,hd,hD⟩ := ih
      refine ⟨min (bound k i) d,lt_min (hBound k i) hd,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hD j hj)
  choose d hD hLower using fun k => hMin k Finset.univ
  let v (k : ℕ) : ℝ := Nat.rec (motive := fun _ => ℝ) 1
    (fun j a => min a (min (d j) (1 / ((j : ℝ) + 2)))) k
  have hv0 : v 0 = 1 := rfl
  have hvK (k : ℕ) : v (k+1) = min (v k) (min (d k) (1/((k : ℝ)+2))) := rfl
  have hV (k : ℕ) : 0 < v k := by
    induction k with
    | zero => rw [hv0]; exact zero_lt_one
    | succ k ih =>
      rw [hvK]
      exact lt_min ih (lt_min (hD k) (one_div_pos.mpr (by positivity)))
  have hAnti : Antitone v := antitone_nat_of_succ_le (fun k => by rw [hvK]; exact min_le_left _ _)
  have hVOne (k : ℕ) : v k ≤ 1 := hv0 ▸ hAnti (Nat.zero_le k)
  have hCap (k : ℕ) : v k ≤ 1 / ((k : ℝ) + 1) := by
    cases k with
    | zero => norm_num [hv0]
    | succ k =>
      have he : ((k+1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [he,hvK]
      exact (min_le_right _ _).trans (min_le_right _ _)
  let u (k : ℕ) : Icc (0 : ℝ) 1 := ⟨v k,(hV k).le,hVOne k⟩
  exact ⟨u,hv0,hV,hAnti,squeeze_zero (fun k => (hV k).le) hCap
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)),
    fun k i => by
      change v (k+1) ≤ bound k i
      rw [hvK]
      exact (min_le_right _ _).trans ((min_le_left _ _).trans (hLower k i (Finset.mem_univ i)))⟩

end WP.Spectral.RelativeGeodesic
