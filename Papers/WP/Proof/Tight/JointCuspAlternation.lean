import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PhysicalSideNoncommute
import Papers.WP.Proof.Local.GenuineCutModuli.ActualPositiveSingletonIntegral

/-! Reduction to alternating side words in a separating cut.
Choose a shortest list of left/right pairs up to conjugacy. A side element
from the common edge can be absorbed by the next or previous pair. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspAlternation

open Set Function
open scoped UpperHalfPlane MatrixGroups

section Groups
variable {G : Type*} [Group G] (L R : Subgroup G)

def related (b c : G) : Prop := ∃ d : G, c = d * b * d⁻¹

lemma self (b : G) : related b b := ⟨1, by group⟩

lemma trans {a b c : G} (h : related a b) (k : related b c) : related a c := by
  obtain ⟨d, rfl⟩ := h
  obtain ⟨e, rfl⟩ := k
  exact ⟨e * d, by group⟩

lemma shift (x y : G) : related (x * y) (y * x) := ⟨y, by group⟩

def pair (p : L × R) : G := p.1.val * p.2.val

def word (w : List (L × R)) := (w.map (pair L R)).prod

lemma append (v w : List (L × R)) :
    word L R (v ++ w) = word L R v * word L R w := by
  simp [word]

lemma cons (p : L × R) (w : List (L × R)) :
    word L R (p :: w) = pair L R p * word L R w := rfl

def Can (x : G) : Prop := ∃ w, word L R w = x

lemma both (x : G) (h : x ∈ L ∨ x ∈ R) : Can L R x := by
  rcases h with h | h
  · exact ⟨[(⟨x,h⟩,1)], by simp [word, pair]⟩
  exact ⟨[(1,⟨x,h⟩)], by simp [word, pair]⟩

lemma mul {x y : G} (hx : Can L R x) (hy : Can L R y) : Can L R (x*y) := by
  obtain ⟨v, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  exact ⟨v ++ w, append L R v w⟩

lemma generated (h : L ⊔ R = ⊤) (b : G) : Can L R b := by
  have hb : b ∈ Subgroup.closure ((L : Set G) ∪ (R : Set G)) := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq, h]
    exact Subgroup.mem_top _
  suffices he : Can L R b ∧ Can L R b⁻¹ from he.1
  induction hb using Subgroup.closure_induction with
  | mem x hx =>
    refine ⟨both L R x hx, both L R _ ?_⟩
    rcases hx with hx | hx
    · exact Or.inl (L.inv_mem hx)
    exact Or.inr (R.inv_mem hx)
  | one =>
    have h₁ : Can L R 1 := ⟨[], rfl⟩
    exact ⟨h₁, by rw [inv_one]; exact h₁⟩
  | mul x y _ _ hx hy =>
    refine ⟨mul L R hx.1 hy.1, ?_⟩
    rw [mul_inv_rev]
    exact mul L R hy.2 hx.2
  | inv x _ hx =>
    rw [inv_inv]
    exact ⟨hx.2, hx.1⟩

def Stays (b : G) : Prop := ∃ c, related b c ∧ (c ∈ L ∨ c ∈ R)

def Shortest (b : G) (w : List (L × R)) : Prop :=
  related b (word L R w) ∧ ∀ v, related b (word L R v) → w.length ≤ v.length

lemma rotate {b : G} {v w : List (L × R)} (h : Shortest L R b (v ++ w)) :
    Shortest L R b (w ++ v) := by
  refine ⟨trans h.1 ?_, fun t ht => ?_⟩
  · rw [append, append]
    exact shift _ _
  · simpa only [List.length_append, Nat.add_comm w.length] using h.2 t ht

lemma nonempty {b : G} (hb : ¬ Stays L R b) {w : List (L × R)}
    (h : Shortest L R b w) : w ≠ [] := by
  rintro rfl
  exact hb ⟨1, h.1, Or.inl (L.one_mem)⟩

lemma left {b : G} (hb : ¬ Stays L R b) {p : L × R} {w : List (L × R)}
    (h : Shortest L R b (p :: w)) : p.1.val ∉ R := by
  intro hp
  have hR : pair L R p ∈ R := R.mul_mem hp p.2.property
  cases w using List.reverseRecOn with
  | nil =>
    exact hb ⟨pair L R p, by simpa only [cons, show word L R [] = 1 from rfl, mul_one]
      using h.1, Or.inr hR⟩
  | append_singleton w q =>
    let t : L × R := (q.1, q.2 * ⟨pair L R p, hR⟩)
    have he : word L R (w ++ [t]) = word L R (w ++ [q]) * pair L R p := by
      rw [append, append]
      simp [word, pair, t, mul_assoc]
    have hr : related b (word L R (w ++ [t])) := by
      rw [he]
      exact trans h.1 (shift _ _)
    have hl := h.2 _ hr
    simp at hl

lemma right {b : G} (hb : ¬ Stays L R b) {p : L × R} {w : List (L × R)}
    (h : Shortest L R b (p :: w)) : p.2.val ∉ L := by
  intro hp
  have hL : pair L R p ∈ L := L.mul_mem p.1.property hp
  cases w with
  | nil =>
    exact hb ⟨pair L R p, by simpa only [cons, show word L R [] = 1 from rfl, mul_one]
      using h.1, Or.inl hL⟩
  | cons q w =>
    let t : L × R := (⟨pair L R p, hL⟩ * q.1, q.2)
    have he : word L R (t :: w) = word L R (p :: q :: w) := by
      simp only [cons, pair, t, Subgroup.coe_mul, mul_assoc]
    have hl := h.2 (t :: w) (he.symm ▸ h.1)
    simp at hl

theorem reduced {b : G} (hg : L ⊔ R = ⊤) (hb : ¬ Stays L R b) :
    ∃ w : List (L × R), w ≠ [] ∧ related b (word L R w) ∧
      ∀ p ∈ w, p.1.val ∉ R ∧ p.2.val ∉ L := by
  classical
  have ex : ∃ n, ∃ w : List (L × R), w.length = n ∧ related b (word L R w) := by
    obtain ⟨w, hw⟩ := generated L R hg b
    exact ⟨_, w, rfl, hw.symm ▸ self b⟩
  obtain ⟨w, hw, hr⟩ := Nat.find_spec ex
  have hm : Shortest L R b w :=
    ⟨hr, fun t ht => hw.trans_le (Nat.find_min' ex ⟨t, rfl, ht⟩)⟩
  refine ⟨w, nonempty L R hb hm, hr, ?_⟩
  intro p hp
  obtain ⟨v, z, rfl⟩ := List.append_of_mem hp
  have ht := rotate L R hm
  exact ⟨left L R hb ht, right L R hb ht⟩

end Groups

end WP.V5.GenuineChildCut.CuspAlternation
end
