import Papers.WP.Proof.Tight.JointCuspGluing
/-! A labelled separating cuff for the planar pocket of a new obstruction.
Its two boundary orders retain all external labels, replace the original
protected end by the cuff on the outside, and put the free cusps last. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspShore

open Set Function MeasureTheory External

variable (g : ℕ) {p k : ℕ} (i : Fin p) (J : Finset (Fin k))

local notation "N" => p + (k + 1)
local notation "a" j:max => Fin.castAdd (k + 1) j
local notation "b" j:max => Fin.natAdd p (Fin.succ j)
local notation "z" => Fin.natAdd p (0 : Fin (k + 1))

abbrev cut : MulticurveCutData N 1 where
  components := 2
  genus := fun c => if c = 0 then 0 else g
  cuspVertex := Fin.addCases (fun j => if j = i then 0 else 1)
    (Fin.cases 0 (fun j => if j ∈ J then 0 else 1))
  edgeVertex := fun e => e.2

local notation "D" => cut g i J

lemma outer_vertex (j : Fin p) :
    (D).cuspVertex (a j) = if j = i then 0 else 1 := by simp [cut]

lemma distinguished : (D).cuspVertex z = 0 := by simp [cut]

lemma free_vertex (j : Fin k) :
    (D).cuspVertex (b j) = if j ∈ J then 0 else 1 := by simp [cut]

lemma connected : (D).ConnectedWithin Finset.univ := by
  refine ⟨Finset.univ_nonempty, ?_⟩
  intro c ha d hb
  by_cases h : c = d
  · subst d
    exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    refine ⟨ha, hb, 0, ?_⟩
    fin_cases c <;> fin_cases d <;> simp_all [cut]

lemma euler : (∑ c, (D).genus c) + 1 + 1 = g + (D).components := by
  change (∑ c : Fin 2, if c = 0 then 0 else g) + 1 + 1 = g + 2
  simp [Fin.sum_univ_two, Nat.add_assoc]

lemma orientation : (D).orientationStabilizerIndex = 1 := by
  have hz : (D).cuspVertex z = 0 := by simp [cut]
  let spec : {f : Fin 1 → Bool // (D).FlipPreserves f} :=
    ⟨fun _ => false, Equiv.refl _, by simp, by simp, by simp⟩
  classical
  rw [MulticurveCutData.orientationStabilizerIndex, Nat.card_eq_fintype_card]
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨spec, ?_⟩
  rintro ⟨f, v, _, hv, he⟩
  apply Subtype.ext
  funext j
  change f j = false
  have h := hv z
  rw [hz] at h
  have e := he j 0
  change v 0 = if f j then (0 : Fin 2).rev else 0 at e
  rw [h] at e
  cases hf : f j
  · rfl
  · rw [hf] at e
    exact ((show (0 : Fin 2) ≠ (0 : Fin 2).rev by decide) e).elim

def edge (c : Fin 2) : {e : Fin 1 × Fin 2 // (D).edgeVertex e = c} := ⟨(0, c), rfl⟩

lemma edge_unique (c : Fin 2) (j : {e : Fin 1 × Fin 2 // (D).edgeVertex e = c}) :
    j = edge g i J c := by
  apply Subtype.ext
  exact Prod.ext (Subsingleton.elim _ _) j.property

def inTag : Fin 3 ⊕ ↥J → (D).Boundary 0
  | .inl j => ![Sum.inl ⟨a i, by simp⟩,
      Sum.inr (edge g i J 0), Sum.inl ⟨z, distinguished g i J⟩] j
  | .inr j => Sum.inl ⟨b j.val, by simp [j.property]⟩

def outTag : Fin p ⊕ ↥(Jᶜ) → (D).Boundary 1
  | .inl j => if h : j = i then Sum.inr (edge g i J 1)
      else Sum.inl ⟨a j, by simp [h]⟩
  | .inr j => Sum.inl ⟨b j.val, by simp [Finset.mem_compl.mp j.property]⟩

lemma onto_in : Surjective (inTag g i J) := by
  rintro (⟨l, hl⟩ | e)
  · induction l using Fin.addCases with
    | left j =>
      have he : j = i := by
        by_contra h
        simp [h] at hl
      subst j
      exact ⟨.inl 0, rfl⟩
    | right j =>
      induction j using Fin.cases with
      | zero => exact ⟨.inl 2, rfl⟩
      | succ j =>
        have he : j ∈ J := by
          by_contra h
          simp [h] at hl
        exact ⟨.inr ⟨j, he⟩, rfl⟩
  · rw [edge_unique g i J 0 e]
    exact ⟨.inl 1, rfl⟩

lemma onto_out : Surjective (outTag g i J) := by
  rintro (⟨l, hl⟩ | e)
  · induction l using Fin.addCases with
    | left j =>
      have he : j ≠ i := by
        intro h
        simp [h] at hl
      exact ⟨.inl j, by simp [outTag, he]⟩
    | right j =>
      induction j using Fin.cases with
      | zero => simp at hl
      | succ j =>
        have he : j ∉ J := by
          intro h
          simp [h] at hl
        exact ⟨.inr ⟨j, Finset.mem_compl.mpr he⟩, rfl⟩
  · exact ⟨.inl i, by simp [outTag, edge_unique g i J 1 e]⟩

lemma total : (D).boundaryCount 0 + (D).boundaryCount 1 = N + 2 := by
  let A := fun j => (D).cuspVertex j = 0
  have h (j : Fin (N)) : (D).cuspVertex j = 1 ↔ ¬A j := by
    unfold A
    generalize (D).cuspVertex j = c
    exact (show ∀ c : Fin 2, c = 1 ↔ ¬ c = 0 by decide) c
  have hE (c : Fin 2) : Fintype.card {e : Fin 1 × Fin 2 // (D).edgeVertex e = c} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨edge g i J c, edge_unique g i J c⟩
  unfold MulticurveCutData.boundaryCount MulticurveCutData.Boundary
  rw [Fintype.card_sum, Fintype.card_sum, hE, hE,
    Fintype.card_congr (Equiv.subtypeEquivRight h), Fintype.card_subtype_compl, Fintype.card_fin]
  have he := Fintype.card_subtype_le A
  rw [Fintype.card_fin] at he
  change Fintype.card {j // A j} + 1 + (N - Fintype.card {j // A j} + 1) = N + 2
  omega

lemma counts :
    (D).boundaryCount 0 = 3 + J.card ∧ (D).boundaryCount 1 = p + (k - J.card) := by
  have h₀ := Fintype.card_le_of_surjective _ (onto_in g i J)
  have h₁ := Fintype.card_le_of_surjective _ (onto_out g i J)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at h₀
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Finset.card_compl,
    Fintype.card_fin] at h₁
  have ht := total g i J
  have hj : J.card ≤ k := by simpa using Finset.card_le_univ J
  unfold MulticurveCutData.boundaryCount at *
  omega

lemma stable (hs : Stable g p) : ∀ c, Stable ((D).genus c) ((D).boundaryCount c) := by
  intro c
  fin_cases c
  · change Stable 0 ((D).boundaryCount 0)
    rw [(counts g i J).1]
    unfold Stable
    omega
  · change Stable g ((D).boundaryCount 1)
    rw [(counts g i J).2]
    unfold Stable at *
    omega

def inner : Fin (3 + J.card) ≃ Fin ((D).boundaryCount 0) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _)
    (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm).trans
      ((Equiv.ofBijective (inTag g i J) ((Fintype.bijective_iff_surjective_and_card _).mpr
        ⟨onto_in g i J, by
          rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
          exact (counts g i J).1.symm⟩)).trans
        (Fintype.equivFin ((D).Boundary 0))))

def outer : Fin (p + (k - J.card)) ≃ Fin ((D).boundaryCount 1) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _)
    (Fintype.equivFinOfCardEq (show Fintype.card ↥(Jᶜ) = k - J.card by
      rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin])).symm).trans
      ((Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).mpr
        ⟨onto_out g i J, by
          rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Finset.card_compl,
            Fintype.card_fin]
          exact (counts g i J).2.symm⟩)).trans (Fintype.equivFin ((D).Boundary 1))))

local notation "A" L:max => Fin.append L (fun _ : Fin (k + 1) => (0 : ℝ))

lemma inner_lengths (L : Fin p → ℝ) (x : Fin 1 → ℝ) :
    inheritedCutLengths (D) 0 (A L) x ∘ inner g i J =
      Fin.append (CuspGluing.sphere (L i) (x 0)) (fun _ : Fin J.card => 0) := by
  funext l
  induction l using Fin.addCases with
  | left j =>
    have ho : inner g i J (Fin.castAdd J.card j) =
        Fintype.equivFin ((D).Boundary 0) (inTag g i J (.inl j)) := by
      rw [inner, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
      rfl
    rw [comp_apply, ho, inheritedCutLengths, Equiv.symm_apply_apply, Fin.append_left]
    fin_cases j
    · exact Fin.append_left L (fun _ : Fin (k + 1) => 0) i
    · rfl
    · exact Fin.append_right L (fun _ : Fin (k + 1) => 0) 0
  | right j =>
    let v := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm j
    have ho : inner g i J (Fin.natAdd 3 j) =
        Fintype.equivFin ((D).Boundary 0) (inTag g i J (.inr v)) := by
      rw [inner, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
      rfl
    rw [comp_apply, ho, inheritedCutLengths, Equiv.symm_apply_apply, Fin.append_right]
    exact Fin.append_right L (fun _ : Fin (k + 1) => 0) v.val.succ

lemma outer_lengths (L : Fin p → ℝ) (x : Fin 1 → ℝ) :
    inheritedCutLengths (D) 1 (A L) x ∘ outer g i J =
      Fin.append (Function.update L i (x 0)) (fun _ : Fin (k - J.card) => 0) := by
  funext l
  induction l using Fin.addCases with
  | left j =>
    have ho : outer g i J (Fin.castAdd (k - J.card) j) =
        Fintype.equivFin ((D).Boundary 1) (outTag g i J (.inl j)) := by
      rw [outer, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
      rfl
    rw [comp_apply, ho, inheritedCutLengths, Equiv.symm_apply_apply, Fin.append_left]
    by_cases h : j = i
    · subst j
      simp [outTag, edge]
    · simp only [outTag, dite_eq_right h, Sum.elim_inl, Function.update_of_ne h]
      exact Fin.append_left L (fun _ : Fin (k + 1) => 0) j
  | right j =>
    let v := (Fintype.equivFinOfCardEq (show Fintype.card ↥(Jᶜ) = k - J.card by
      rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin])).symm j
    have ho : outer g i J (Fin.natAdd p j) =
        Fintype.equivFin ((D).Boundary 1) (outTag g i J (.inr v)) := by
      rw [outer, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
      rfl
    rw [comp_apply, ho, inheritedCutLengths, Equiv.symm_apply_apply, Fin.append_right]
    exact Fin.append_right L (fun _ : Fin (k + 1) => 0) v.val.succ

lemma inherited_nonneg (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j) (x : PositiveLengths 1)
    (c : Fin 2) : ∀ j, 0 ≤ inheritedCutLengths (D) c (A L) x.val j := by
  intro j
  unfold inheritedCutLengths
  cases (Fintype.equivFin ((D).Boundary c)).symm j with
  | inl l => exact CuspDefect.append_nonneg L hL (k + 1) l.val
  | inr l => exact (x.property l.val.1).le

end WP.V5.GenuineChildCut.CuspShore
end
