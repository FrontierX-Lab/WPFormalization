import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDeepFront

/-! Terminal addresses satisfying the ceiling and subtree conditions. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open Visibility

variable {V : Type} {c : CyclicLabelledContour V} {E a b A : ℕ}
  {U : ℤ} {P : Forest → Prop} {u : Forest} {x g : ℤ} {q : Site}

def withinBand (U : ℤ) (P : Forest → Prop) : Forest → ℤ → Site → Prop
  | .nil, _, _ => P .nil
  | .node i l r, x, q =>
    if 0 < x then x < U ∧
      (∀ v, q = leftSite v → withinBand U P l (offspring x i) v) ∧
      (∀ v, q = rightSite v → withinBand U P r x v)
    else P (.node i l r)

open _root_.Classical in
def filteredSites (U : ℤ) (P : Forest → Prop) : Forest → ℤ → ℤ → Finset Site
  | .nil, x, _ => if x = 0 ∧ P .nil then {([], 0)} else ∅
  | .node i l r, x, g =>
    if 0 < x ∧ x < U then
      (filteredSites U P l (offspring x i) (childGap g i)).image leftSite ∪
      if openChild x g i l then (filteredSites U P r x g).image rightSite else ∅
    else if x = 0 ∧ P (.node i l r) then {([], 0)} else ∅

theorem withinBand_all (h : x + u.numNodes < U) :
    withinBand U (fun _ => True) u x q := by
  induction u generalizing x q with
  | nil => exact trivial
  | node i l r hl hr =>
    rw [withinBand]
    split
    · rw [BinaryTree.numNodes] at h
      refine ⟨by omega, fun v _ => hl ?_, fun v _ => hr ?_⟩
      · unfold offspring
        omega
      omega
    trivial

theorem filteredSites_card (U : ℤ) (P : Forest → Prop) (u : Forest) (x g : ℤ) :
    (filteredSites U P u x g).card ≤ tally U P u x g := by
  classical
  induction u generalizing x g with
  | nil =>
    rw [filteredSites, tally]
    split <;> simp
  | node i l r hl hr =>
    rw [filteredSites, tally]
    split
    · apply le_trans (Finset.card_union_le _ _)
      refine Nat.add_le_add (Finset.card_image_le.trans (hl _ _)) ?_
      split
      · exact Finset.card_image_le.trans (hr _ _)
      exact le_rfl
    split <;> simp

theorem DeepEnd.filtered (h : DeepEnd c E a b A u x g q) (hb : withinBand U P u x q) :
    q ∈ filteredSites U P u x g := by
  classical
  induction u generalizing A x g q with
  | nil =>
    obtain ⟨_, _, _, _, _, _, hr, hs, _, ht⟩ := h
    have hv := ht.bounds
    rw [BinaryTree.numNodes] at hv
    have he : q = ([], x) := ht.unique (by
      rw [show _ = A from le_antisymm (by omega) hv.1]
      exact AtSite.root A .nil x)
    have hx := (ht.label hr.2.2.1).symm.trans hs.finish
    rw [he] at hx
    change x = 0 at hx
    rw [withinBand] at hb
    simp [he, filteredSites, hx, hb]
  | node i l r hl hr =>
    obtain ⟨hx, hq, hh⟩ := h.endpoint.level
    rw [withinBand] at hb
    rcases hx.eq_or_lt with rfl | hx
    · simp only [lt_self_iff_false, ↓reduceIte] at hb
      simp [filteredSites, hh rfl, hb]
    rw [ite_eq_left hx] at hb
    rw [filteredSites, ite_eq_left (And.intro hx hb.1), Finset.mem_union]
    obtain ⟨hg, p, n, s, t, hp, hreg, hs, he, ht⟩ := h
    rcases ht.split with ⟨_, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact (hx.ne' hq).elim
    · exact Or.inl (Finset.mem_image.mpr
        ⟨v, hl (deep_left hg hp hreg hs he hv) (hb.2.1 _ rfl), rfl⟩)
    obtain ⟨hw, hz⟩ := deep_right hg hp hreg hs he hv
    rw [ite_eq_left hw]
    exact Or.inr (Finset.mem_image.mpr ⟨v, hr hz (hb.2.2 _ rfl), rfl⟩)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
