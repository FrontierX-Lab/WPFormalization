import Mathlib

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open Finset

/-- Counts both sides of the frequency interval without adding a spurious zero mode. -/
lemma folded_positive_count (m : ℕ) (A : ℝ) (hA : 0≤A) :
    ((Finset.univ.filter (fun j : Fin m => 0<j.val ∧
      ((min j.val (m-j.val):ℕ):ℝ)≤A)).card:ℝ)≤2*A := by
  classical
  let s : Finset (Fin m) := univ.filter (fun j => 0<j.val ∧ ((min j.val (m-j.val):ℕ):ℝ)≤A)
  let l : Finset (Fin m) := univ.filter (fun j => 0<j.val ∧ (j.val:ℝ)≤A)
  let r : Finset (Fin m) := univ.filter (fun j => ((m-j.val:ℕ):ℝ)≤A)
  have hl : l.card≤Nat.floor A := by
    suffices hx : l.card≤(range (Nat.floor A)).card by simpa only [card_range] using hx
    apply card_le_card_of_injOn (s:=l) (t:=range (Nat.floor A)) (fun j : Fin m => j.val-1)
    · intro j hj
      obtain ⟨_,hp,hj⟩ := mem_filter.mp hj
      have hb : j.val≤Nat.floor A := (Nat.le_floor_iff hA).mpr hj
      change j.val-1∈range (Nat.floor A)
      apply mem_range.mpr
      omega
    · intro j hj k hk he
      obtain ⟨_,hp,_⟩ := mem_filter.mp hj
      obtain ⟨_,hq,_⟩ := mem_filter.mp hk
      change j.val-1=k.val-1 at he
      apply Fin.ext
      omega
  have hr : r.card≤Nat.floor A := by
    suffices hx : r.card≤(range (Nat.floor A)).card by simpa only [card_range] using hx
    apply card_le_card_of_injOn (s:=r) (t:=range (Nat.floor A)) (fun j : Fin m => m-j.val-1)
    · intro j hj
      obtain ⟨_,hj⟩ := mem_filter.mp hj
      have hb : m-j.val≤Nat.floor A := (Nat.le_floor_iff hA).mpr hj
      change m-j.val-1∈range (Nat.floor A)
      apply mem_range.mpr
      have hlt := j.isLt
      omega
    · intro j hj k hk he
      have hjlt := j.isLt
      have hklt := k.isLt
      change m-j.val-1=m-k.val-1 at he
      apply Fin.ext
      omega
  have hsub : s⊆l∪r := by
    intro j hj
    obtain ⟨_,hp,hj⟩ := mem_filter.mp hj
    have hmin : min (j.val:ℝ) ((m-j.val:ℕ):ℝ)≤A := by simpa only [Nat.cast_min] using hj
    rcases min_le_iff.mp hmin with hj | hj
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hp,hj⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hj⟩)
  have hcard : s.card≤2*Nat.floor A := by
    have hh := (card_le_card hsub).trans (card_union_le l r)
    omega
  have hcast : (s.card:ℝ)≤2*(Nat.floor A:ℝ) := by exact_mod_cast hcard
  exact hcast.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hA) (by norm_num))

end WP.V5.CoefficientsVolume.GraphCycleLowCount
