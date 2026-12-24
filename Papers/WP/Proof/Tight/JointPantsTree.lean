import Papers.WP.Proof.Tight.JointCuspPartition
import Papers.WP.Proof.Tight.JointPrunedWeights
/-! In a genus zero coarse chamber, the gluing of trivalent chambers
is a tree. Summing the triangle inequalities gives the polygon
inequality for any selected exterior slot. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.PantsTree

open Set Function WP.External PantsVertex PrunedWeights

section Tree

variable {V I : Type*}

theorem root_sum (T : Finset V) (F : Finset I) (a : I → Fin 2 → V) (q : V → ℕ) (w : I → ℕ)
    (v : V) (hv : v ∈ T) (hcard : F.card + 1 = T.card)
    (hweight : ∀ e ∈ F, ∀ s, w e ≤ q (a e s))
    (hcross : ∀ U : Finset V, U ⊆ T → v ∈ U → U ≠ T →
      ∃ e ∈ F, ∃ s, a e s.rev ∈ U ∧ a e s ∉ U ∧ a e s ∈ T) :
    q v + (∑ e ∈ F, w e) ≤ ∑ x ∈ T, q x := by
  classical
  let good (U : Finset V) : Prop :=
    v ∈ U ∧ ∃ H : Finset I, H ⊆ F ∧ (∀ e ∈ H, ∀ s, a e s ∈ U) ∧ H.card + 1 = U.card ∧
      q v + (∑ e ∈ H, w e) ≤ ∑ x ∈ U, q x
  let L := T.powerset.filter good
  have h₀ : L.Nonempty := by
    refine ⟨{v}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simpa using hv), ?_⟩⟩
    exact ⟨Finset.mem_singleton_self v, ∅, Finset.empty_subset _, by simp, by simp, by simp⟩
  obtain ⟨U, hU, hmax⟩ := Finset.exists_max_image L Finset.card h₀
  obtain ⟨hUT, hvU, H, hHF, hb, hsize, hsum⟩ := Finset.mem_filter.mp hU
  have hsub := Finset.mem_powerset.mp hUT
  by_cases h : U = T
  · subst U
    have hEq := Finset.eq_of_subset_of_card_le hHF (by omega)
    rw [← hEq]
    exact hsum
  obtain ⟨e, he, s, hd, hne, hT⟩ := hcross U hsub hvU h
  have hn : e ∉ H := fun h => hne (hb e h s)
  have hin : insert (a e s) U ∈ L := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hT hsub),
      Finset.mem_insert_of_mem hvU, insert e H, Finset.insert_subset he hHF, ?_, ?_, ?_⟩
    · intro f hf t
      rcases Finset.mem_insert.mp hf with heq|h
      · subst f
        by_cases ht : t = s
        · exact Finset.mem_insert.mpr (Or.inl (congrArg (a e) ht))
        have hs : t = s.rev := by fin_cases t <;> fin_cases s <;> first | rfl | exact (ht rfl).elim
        exact Finset.mem_insert_of_mem (hs.symm ▸ hd)
      exact Finset.mem_insert_of_mem (hb _ h t)
    · rw [Finset.card_insert_of_notMem hn, Finset.card_insert_of_notMem hne, hsize]
    rw [Finset.sum_insert hn, Finset.sum_insert hne]
    have hq := hweight e he s
    omega
  have hle := hmax _ hin
  rw [Finset.card_insert_of_notMem hne] at hle
  omega

end Tree

section Chamber

variable {n r : ℕ} {A : MulticurveCutData n r} {E : MulticurveCutData n 1}
  {ι : Fin 1 ↪ Fin r} (G : A.Gluing ι E) (v : Fin E.components)

local notation "U" => Finset.univ.filter (fun x => G.vertexMap x = v)
local notation "F" => Finset.univ.filter (fun f : Fin r =>
  f ∉ range ι ∧ G.vertexMap (A.edgeVertex (f, 0)) = v)

lemma outgoing (x : Fin A.components) (W : Finset (Fin A.components)) (hW : W ⊆ U)
    (hx : x ∈ W) (hne : W ≠ U) : ∃ f ∈ F, ∃ s : Fin 2, A.edgeVertex (f, s.rev) ∈ W ∧
      A.edgeVertex (f, s) ∉ W ∧ A.edgeVertex (f, s) ∈ U := by
  obtain ⟨y, hy, hy'⟩ := Finset.exists_of_ssubset (show W ⊂ U from
    ⟨hW, fun h => hne (Finset.Subset.antisymm hW h)⟩)
  have hpath := G.fiber_connected x y (((Finset.mem_filter.mp (hW hx)).2).trans
    (Finset.mem_filter.mp hy).2.symm)
  clear hy
  induction hpath with
  | refl => exact (hy' hx).elim
  | @tail a b h₁ h₂ ih =>
    by_cases ha : a ∈ W
    · have hv := (Finset.mem_filter.mp (hW ha)).2
      obtain ⟨f, hf, ⟨h₀, h₁⟩|⟨h₀, h₁⟩⟩ := h₂
      · have hp := (congrArg G.vertexMap h₀).trans hv
        have hq := (G.deleted_same_vertex f hf).symm.trans hp
        exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, hp⟩, 1, h₀.symm ▸ ha,
          h₁.symm ▸ hy', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
      have hq := (congrArg G.vertexMap h₀).trans hv
      have hp := (G.deleted_same_vertex f hf).trans hq
      exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, hp⟩, 0, h₀.symm ▸ ha,
        h₁.symm ▸ hy', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    exact ih ha

lemma rooted (hg : ∀ c, A.genus c = 0) (hv : E.genus v = 0) (w : Fin n ⊕ Fin r → ℕ)
    (ht : Triangle A w) (x : Fin A.components) (hx : G.vertexMap x = v) (b : A.Boundary x) :
    2 * w (index A x b) + ∑ f ∈ F, 2 * w (.inr f) ≤ ∑ y ∈ U, around A w y := by
  have hχ := G.genus_euler v
  simp only [hv, hg, Finset.sum_const_zero, zero_add] at hχ
  have hwt (f : Fin r) (_ : f ∈ F) (s : Fin 2) :
      2 * w (.inr f) ≤ around A w (A.edgeVertex (f, s)) :=
    ht _ (.inr ⟨(f, s), rfl⟩)
  have hh := root_sum U F (fun f s => A.edgeVertex (f, s)) (around A w)
    (fun f => 2 * w (.inr f)) x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    hχ.symm hwt (outgoing G v x)
  exact (Nat.add_le_add_right (ht x b) _).trans hh

variable (s : Fin 2) (hs : E.edgeVertex (0, s) = v) (hs' : E.edgeVertex (0, s.rev) ≠ v)
local notation "a₀" => (if G.flip 0 then s.rev else s)

include hs in
lemma root_in : G.vertexMap (A.edgeVertex (ι 0, a₀)) = v :=
  (G.edge_eq 0 s).symm.trans hs

include hs' in
lemma root_out : G.vertexMap (A.edgeVertex (ι 0, (a₀).rev)) ≠ v := by
  rw [G.edge_eq] at hs'
  cases h : G.flip 0 <;> simpa [h] using hs'

include hs hs' in
lemma slots (w : Fin n ⊕ Fin r → ℕ) :
    (∑ y ∈ U, around A w y) = (∑ i, if E.cuspVertex i = v then w (.inl i) else 0) +
      (w (.inr (ι 0)) + ∑ f ∈ F, 2 * w (.inr f)) := by
  rw [incidences]
  congr 1
  · simp [G.cusp_eq]
  have ha := root_in G v s hs
  have hb := root_out G v s hs'
  have hc (f : Fin r) : (∑ j, if A.edgeVertex (f, j) ∈ U then w (.inr f) else 0) =
      (if f = ι 0 then w (.inr f) else 0) +
        (if f ∉ range ι ∧ G.vertexMap (A.edgeVertex (f, 0)) = v then 2 * w (.inr f) else 0) := by
    rw [Fin.sum_univ_two]
    by_cases h : f = ι 0
    · subst f
      have hn : ι 0 ∈ range ι := ⟨0, rfl⟩
      generalize a₀ = t at ha hb
      fin_cases t <;> simp at ha hb <;> simp [hn, ha, hb]
    have hn : f ∉ range ι := by
      rintro ⟨t, rfl⟩
      exact h (congrArg ι (Subsingleton.elim _ _))
    simp [h, hn, G.deleted_same_vertex f hn, two_mul]
    split <;> simp
  simp_rw [hc]
  rw [Finset.sum_add_distrib, Finset.sum_filter]
  simp

include G hs hs' in
lemma balanced (hg : ∀ c, A.genus c = 0) (hv : E.genus v = 0) (w : Fin n ⊕ Fin r → ℕ)
    (ht : Triangle A w) (i : Fin n) (hi : E.cuspVertex i = v)
    (hfree : ∀ j, E.cuspVertex j = v → j ≠ i → w (.inl j) = 0) :
    w (.inr (ι 0)) = w (.inl i) := by
  have he := slots G v s hs hs' w
  have h₀ : (∑ j, if E.cuspVertex j = v then w (.inl j) else 0) = w (.inl i) := by
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left hi]
    · intro j _ hj
      split
      · exact hfree j ‹_› hj
      rfl
    exact fun h => (h (Finset.mem_univ i)).elim
  rw [h₀] at he
  have h₁ := rooted G v hg hv w ht _ (root_in G v s hs)
    (.inr ⟨(ι 0, a₀), rfl⟩)
  have h₂ := rooted G v hg hv w ht _ ((G.cusp_eq i).symm.trans hi) (.inl ⟨i, rfl⟩)
  rw [he] at h₁ h₂
  simp only [index, Sum.elim_inr, Sum.elim_inl] at h₁ h₂
  omega

end Chamber
def Shore {n : ℕ} (E : MulticurveCutData n 1) (m : ℕ) (i : Fin n) : Prop :=
  ∃ s : Fin 2, E.edgeVertex (0, s) ≠ E.edgeVertex (0, s.rev) ∧
    E.genus (E.edgeVertex (0, s)) = 0 ∧
    E.cuspVertex i = E.edgeVertex (0, s) ∧
    ∀ a, E.cuspVertex a = E.edgeVertex (0, s) → a = i ∨ m ≤ a.val

lemma shore_iff {n : ℕ} (E : MulticurveCutData n 1) (m : ℕ) (i : Fin n) :
    Shore E m i ↔
      E.edgeVertex (0, 0) ≠ E.edgeVertex (0, 1) ∧ E.genus (E.cuspVertex i) = 0 ∧
        (∃ s, E.edgeVertex (0, s) = E.cuspVertex i) ∧
        ∀ a, E.cuspVertex a = E.cuspVertex i → a = i ∨ m ≤ a.val := by
  constructor
  · rintro ⟨s, hne, hg, hi, h⟩
    rw [hi]
    refine ⟨?_, hg, ⟨s, rfl⟩, h⟩
    fin_cases s
    · exact hne
    exact hne.symm
  rintro ⟨hne, hg, ⟨s, hs⟩, h⟩
  refine ⟨s, ?_, hs.symm ▸ hg, hs.symm, ?_⟩
  · fin_cases s
    · exact hne
    exact hne.symm
  rw [hs]
  exact h

lemma partition_iff {n : ℕ} (E : MulticurveCutData n 1) (m : ℕ) (i j : Fin n)
    (hi : i.val < m) (hj : j.val = m) :
    CuspPartition.IsPartition E m i j ↔ Shore E m i ∧ ¬Shore E (m + 1) i := by
  constructor
  · rintro ⟨s, hs, hg, h₀, h₁, hp⟩
    refine ⟨⟨s, hs, hg, h₀, hp⟩, ?_⟩
    intro h
    have hx := ((shore_iff E _ _).mp h).2.2.2 j (h₁.trans h₀.symm)
    omega
  rintro ⟨⟨s, hs, hg, h₀, hp⟩, hn⟩
  refine ⟨s, hs, hg, h₀, ?_, hp⟩
  by_contra h
  apply hn
  refine ⟨s, hs, hg, h₀, ?_⟩
  intro a ha
  have hne : a ≠ j := fun e => h (e ▸ ha)
  have h₁ := hp a ha
  omega

end WP.V5.GenuineChildCut.PantsTree
end
