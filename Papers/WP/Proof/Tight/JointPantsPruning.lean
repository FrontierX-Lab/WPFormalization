import Papers.WP.Proof.Tight.JointPantsVertex
import Papers.WP.Proof.External.MulticurveRestrictionGeometry
/-! Propagate dead peripheral classes through a trivalent cut.
At each chamber, killing two slots kills the third. The first time
an interior cuff dies determines an orientation towards that cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.PantsPruning

open Set Function WP.External PantsHolonomy PantsVertex

variable {n r : ℕ} (A : MulticurveCutData n r) (S : Fin n → Prop)

def stage : ℕ → Fin n ⊕ Fin r → Prop
  | 0 => Sum.elim S (fun _ => False)
  | t + 1 => fun z => stage t z ∨ ∃ (v : Fin A.components) (x y w : A.Boundary v),
      index A v w = z ∧ x ≠ y ∧ stage t (index A v x) ∧ stage t (index A v y)

def closed (z : Fin n ⊕ Fin r) : Prop := ∃ t, stage A S t z

lemma monotone {t k : ℕ} {z} (h : t ≤ k) (hz : stage A S t z) : stage A S k z := by
  induction h with
  | refl => exact hz
  | step _ ih => exact Or.inl ih

lemma initial {i : Fin n} (hi : S i) : closed A S (.inl i) := ⟨0, hi⟩

lemma valid (v : Fin A.components) : Valid (closed A S ∘ index A v) := by
  rintro i j h ⟨t, ht⟩ ⟨k, hk⟩ w
  exact ⟨max t k + 1, Or.inr ⟨v, i, j, w, rfl, h, monotone A S (le_max_left _ _) ht,
    monotone A S (le_max_right _ _) hk⟩⟩

lemma cusp_source (i : Fin n) (hi : ¬S i) {t : ℕ} (h : stage A S t (.inl i))
    (v : Fin A.components) (hv : A.cuspVertex i = v) (b : A.Boundary v) :
    stage A S t (index A v b) := by
  induction t with
  | zero => exact (hi h).elim
  | succ t ih =>
    rcases h with h|⟨u, x, y, w, hw, hxy, hx, hy⟩
    · exact Or.inl (ih h)
    rcases w with w|w
    · have e : w.val = i := Sum.inl.inj hw
      have eu : u = v := w.property.symm.trans ((congrArg A.cuspVertex e).trans hv)
      subst u
      exact Or.inr ⟨v, x, y, b, rfl, hxy, hx, hy⟩
    exact (Sum.inr_ne_inl hw).elim

def time (e : Fin r) : ℕ := by
  classical
  exact if h : closed A S (.inr e) then Nat.find h else 0

lemma earliest {e : Fin r} (h : closed A S (.inr e)) :
    stage A S (time A S e) (.inr e) := by
  classical
  rw [time, dite_eq_left h]
  exact Nat.find_spec h

lemma before {e : Fin r} {t : ℕ} (h : stage A S t (.inr e)) : time A S e ≤ t := by
  classical
  have hh : closed A S (.inr e) := ⟨t, h⟩
  rw [time, dite_eq_left hh]
  exact Nat.find_min' hh h

def sideSlot (e : Fin r) (s : Fin 2) : A.Boundary (A.edgeVertex (e, s)) :=
  .inr ⟨(e, s), rfl⟩

def Sends (e : Fin r) (s : Fin 2) : Prop :=
  ∀ x : A.Boundary (A.edgeVertex (e, s)), x ≠ sideSlot A e s →
    ∃ t, t < time A S e ∧ stage A S t (index A _ x)

lemma forced (ht : ∀ v, A.boundaryCount v = 3) (e : Fin r)
    (h : closed A S (.inr e)) : ∃ s, Sends A S e s := by
  have h₀ := earliest A S h
  generalize he : time A S e = m at h₀
  cases m with
  | zero => exact (show False from h₀).elim
  | succ m =>
    have hn : ¬stage A S m (.inr e) := fun h => by
      have hh := before A S h
      omega
    rcases h₀ with h₀|⟨v, x, y, w, hw, hxy, hx, hy⟩
    · exact (hn h₀).elim
    have h₁ : x ≠ w := fun h => hn ((congrArg (index A v) h).trans hw ▸ hx)
    have h₂ : y ≠ w := fun h => hn ((congrArg (index A v) h).trans hw ▸ hy)
    have h₃ (z : A.Boundary v) (hz : z ≠ w) : stage A S m (index A v z) := by
      by_cases hx' : x = z
      · exact hx' ▸ hx
      by_cases hy' : y = z
      · exact hy' ▸ hy
      exact (hz (trivalent (α := A.Boundary v) (ht v) x y z w hxy hx' h₁ hy' h₂)).elim
    rcases w with w|⟨⟨e', s⟩, hw'⟩
    · exact (Sum.inl_ne_inr hw).elim
    have he' : e' = e := Sum.inr.inj hw
    subst e' v
    exact ⟨s, fun z hz => ⟨m, by omega, h₃ z hz⟩⟩

def out (e : Fin r) : Fin 2 := by
  classical
  exact if h : ∃ s, Sends A S e s then h.choose else 0

def source (e : Fin r) := A.edgeVertex (e, out A S e)
def target (e : Fin r) := A.edgeVertex (e, (out A S e).rev)

section Active

variable (ht : ∀ v, A.boundaryCount v = 3)
include ht

lemma emits {e : Fin r} (he : closed A S (.inr e)) : Sends A S e (out A S e) := by
  classical
  have h := forced A S ht e he
  rw [out, dite_eq_left h]
  exact h.choose_spec

lemma cusp_selected {e : Fin r} (he : closed A S (.inr e))
    (i : Fin n) (hi : A.cuspVertex i = source A S e) : S i := by
  by_contra h
  obtain ⟨t, h₁, h₂⟩ := emits A S ht he (.inl ⟨i, hi⟩) Sum.inl_ne_inr
  have hh := cusp_source A S i h h₂ _ hi (sideSlot A e (out A S e))
  exact h₁.not_ge (before A S (e := e) hh)

lemma earlier {e : Fin r} (he : closed A S (.inr e)) (f : Fin r) (s : Fin 2)
    (hf : A.edgeVertex (f, s) = source A S e) (hne : (f, s) ≠ (e, out A S e)) :
    closed A S (.inr f) ∧ time A S f < time A S e := by
  obtain ⟨t, h₁, h₂⟩ := emits A S ht he (.inr ⟨(f, s), hf⟩)
    (fun h => hne (congrArg Subtype.val (Sum.inr.inj h)))
  exact ⟨⟨t, h₂⟩, (before A S (e := f) h₂).trans_lt h₁⟩

lemma toward {e : Fin r} (he : closed A S (.inr e)) (f : Fin r) (s : Fin 2)
    (hf : A.edgeVertex (f, s) = source A S e) (hne : (f, s) ≠ (e, out A S e)) :
    closed A S (.inr f) ∧ time A S f < time A S e ∧ s = (out A S f).rev := by
  obtain ⟨hf', hlt⟩ := earlier A S ht he f s hf hne
  refine ⟨hf', hlt, ?_⟩
  have hs : s ≠ out A S f := by
    intro h
    subst s
    have hne' : (e, out A S e) ≠ (f, out A S f) := Ne.symm hne
    exact hlt.asymm (earlier A S ht hf' e _ hf.symm hne').2
  generalize out A S f = x at *
  fin_cases s <;> fin_cases x <;> first | rfl | exact (hs rfl).elim

lemma unique_sender {e f : Fin r} (he : closed A S (.inr e)) (hf : closed A S (.inr f))
    (h : source A S e = source A S f) : e = f := by
  by_contra hne
  have hn : (e, out A S e) ≠ (f, out A S f) := fun h => hne (congrArg Prod.fst h)
  exact (earlier A S ht he _ _ h.symm (Ne.symm hn)).2.asymm
    (earlier A S ht hf _ _ h hn).2

lemma source_ne_target {e : Fin r} (he : closed A S (.inr e)) :
    source A S e ≠ target A S e := by
  intro h
  have hs : (e, (out A S e).rev) ≠ (e, out A S e) := by
    generalize out A S e = s
    intro h₁
    have h₂ := congrArg Prod.snd h₁
    change s.rev = s at h₂
    fin_cases s <;> simp at h₂
  exact lt_irrefl _ (earlier A S ht he _ _ h.symm hs).2

end Active

def Child (x y : Fin A.components) : Prop :=
  ∃ e : Fin r, closed A S (.inr e) ∧ target A S e = x ∧ source A S e = y

def Tree (e : Fin r) : Fin A.components → Prop :=
  Relation.ReflTransGen (Child A S) (source A S e)

lemma root (e : Fin r) : Tree A S e (source A S e) := Relation.ReflTransGen.refl

section Tree

variable (ht : ∀ v, A.boundaryCount v = 3) {e : Fin r} (he : closed A S (.inr e))
include ht he

lemma parent {v} (h : Tree A S e v) :
    ∃ f, closed A S (.inr f) ∧ source A S f = v ∧ time A S f ≤ time A S e ∧
      (f = e ∨ Tree A S e (target A S f)) := by
  unfold Tree at h
  induction h with
  | refl => exact ⟨e, he, rfl, le_rfl, Or.inl rfl⟩
  | tail h hch ih =>
    obtain ⟨f, hf, h₁, h₂⟩ := hch
    obtain ⟨a, ha, ha', h₃, _⟩ := ih
    have hv := h₁.trans ha'.symm
    have hne : (f, (out A S f).rev) ≠ (a, out A S a) := by
      intro hn
      have hfa := congrArg Prod.fst hn
      change f = a at hfa
      subst a
      exact source_ne_target A S ht hf hv.symm
    have hlt := (earlier A S ht ha _ _ hv hne).2
    exact ⟨f, hf, h₂, hlt.le.trans h₃, Or.inr (h₁.symm ▸ h)⟩

lemma other_side : ¬Tree A S e (target A S e) := by
  intro h
  obtain ⟨a, ha, hh, hle, _⟩ := parent A S ht he h
  have hne : (e, (out A S e).rev) ≠ (a, out A S a) := by
    intro hn
    have hea := congrArg Prod.fst hn
    change e = a at hea
    subst a
    exact source_ne_target A S ht he hh
  exact hle.not_gt (earlier A S ht ha _ _ hh.symm hne).2


lemma adjacent {f : Fin r} {s : Fin 2} (hf : f ≠ e)
    (h : Tree A S e (A.edgeVertex (f, s))) :
    Tree A S e (A.edgeVertex (f, s.rev)) ∧ closed A S (.inr f) := by
  obtain ⟨a, ha, hh, _, hn⟩ := parent A S ht he h
  by_cases h₀ : (f, s) = (a, out A S a)
  · have hf' := congrArg Prod.fst h₀
    change f = a at hf'
    subst a
    have hs := congrArg Prod.snd h₀
    change s = out A S f at hs
    rw [hs]
    exact ⟨hn.resolve_left hf, ha⟩
  obtain ⟨hf', _, hs⟩ := toward A S ht ha f s hh.symm h₀
  refine ⟨?_, hf'⟩
  rw [hs, Fin.rev_rev]
  rw [hs] at h
  exact Relation.ReflTransGen.tail h ⟨f, hf', rfl, rfl⟩

lemma connected {ι : Fin 1 ↪ Fin r} (hι : ι 0 = e) {v w} (hv : Tree A S e v)
    (h : Relation.ReflTransGen (A.DeletedAdjacent ι) v w) :
    Tree A S e w := by
  induction h with
  | refl => exact hv
  | tail _ h ih =>
    obtain ⟨f, hf, h₀|h₁⟩ := h
    · have hne : f ≠ e := fun h => hf ⟨0, hι.trans h.symm⟩
      rw [← h₀.1] at ih
      rw [← h₀.2]
      exact (adjacent A S ht he hne ih).1
    have hne : f ≠ e := fun h => hf ⟨0, hι.trans h.symm⟩
    rw [← h₁.1] at ih
    rw [← h₁.2]
    exact (adjacent A S ht he hne ih).1

end Tree

section Coarsen

variable {ι : Fin 1 ↪ Fin r} {E : MulticurveCutData n 1} (G : A.Gluing ι E)
  (ht : ∀ v, A.boundaryCount v = 3) (he : closed A S (.inr (ι 0)))
local notation "v₀" => G.vertexMap (source A S (ι 0))
include ht he

lemma fibre {w} (hw : G.vertexMap w = v₀) : Tree A S (ι 0) w :=
  connected A S ht he (ι := ι) rfl (root A S (ι 0)) (G.fiber_connected _ _ hw.symm)

lemma cusp_in_fibre (i : Fin n) (hi : E.cuspVertex i = v₀) : S i := by
  rw [G.cusp_eq] at hi
  obtain ⟨f, hf, h, _⟩ := parent A S ht he (fibre A S G ht he hi)
  exact cusp_selected A S ht hf i h.symm

lemma separates : G.vertexMap (target A S (ι 0)) ≠ v₀ :=
  fun h => other_side A S ht he (fibre A S G ht he h)

lemma senders (f : Fin r) (hf : f ∉ range ι) (h : G.vertexMap (A.edgeVertex (f, 0)) = v₀) :
    closed A S (.inr f) ∧ G.vertexMap (source A S f) = v₀ := by
  have h₀ := fibre A S G ht he h
  have hne : f ≠ ι 0 := fun h => hf ⟨0, h.symm⟩
  refine ⟨(adjacent A S ht he hne h₀).2, ?_⟩
  unfold source
  generalize out A S f = s
  fin_cases s
  · exact h
  exact (G.deleted_same_vertex f hf).symm.trans h

lemma planar (hg : ∀ v, A.genus v = 0) : E.genus v₀ = 0 := by
  let sides := Finset.univ.filter (fun f : Fin r =>
    f ∉ range ι ∧ G.vertexMap (A.edgeVertex (f, 0)) = v₀)
  let vertices := Finset.univ.filter (fun v => G.vertexMap v = v₀)
  have h (f) (hf : f ∈ insert (ι 0) sides) :
      closed A S (.inr f) ∧ G.vertexMap (source A S f) = v₀ := by
    rcases Finset.mem_insert.mp hf with h|h
    · subst f
      exact ⟨he, rfl⟩
    obtain ⟨_, h₁, h₂⟩ := Finset.mem_filter.mp h
    exact senders A S G ht he _ h₁ h₂
  have hle : (insert (ι 0) sides).card ≤ vertices.card :=
    Finset.card_le_card_of_injOn (source A S)
      (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h f hf).2⟩)
      (fun a ha b hb h₁ => unique_sender A S ht (h a ha).1 (h b hb).1 h₁)
  have hn : ι 0 ∉ sides :=
    fun h => (Finset.mem_filter.mp h).2.1 ⟨0, rfl⟩
  rw [Finset.card_insert_of_notMem hn] at hle
  have hχ := G.genus_euler v₀
  change E.genus v₀ + vertices.card = (∑ v ∈ vertices, A.genus v) + sides.card + 1 at hχ
  simp only [hg, Finset.sum_const_zero, zero_add] at hχ
  omega

include G in
theorem side (hg : ∀ v, A.genus v = 0) :
    ∃ s : Fin 2, E.edgeVertex (0, s) ≠ E.edgeVertex (0, s.rev) ∧
      E.genus (E.edgeVertex (0, s)) = 0 ∧
      ∀ i, E.cuspVertex i = E.edgeVertex (0, s) → S i := by
  let x := out A S (ι 0)
  let s := if G.flip 0 then x.rev else x
  have h₀ : E.edgeVertex (0, s) = v₀ := by
    rw [G.edge_eq]
    cases h : G.flip 0 <;> simp [s, h, x, source]
  have h₁ : E.edgeVertex (0, s.rev) = G.vertexMap (target A S (ι 0)) := by
    rw [G.edge_eq]
    cases h : G.flip 0 <;> simp [s, h, x, target]
  refine ⟨s, ?_⟩
  rw [h₀, h₁]
  exact ⟨(separates A S G ht he).symm, planar A S G ht he hg, cusp_in_fibre A S G ht he⟩

end Coarsen

lemma third {α : Type*} [Fintype α] (hc : Fintype.card α = 3)
    {K : α → Prop} (hv : Valid K) (x : α) (h : ∀ y, y ≠ x → K y) : K x := by
  let u := (Fintype.equivFin α).trans (finCongr hc)
  have hh : ∃ a b : Fin 3, a ≠ b ∧ a ≠ u x ∧ b ≠ u x := by
    generalize u x = y
    revert y
    decide
  obtain ⟨a, b, hab, ha, hb⟩ := hh
  exact hv (u.symm a) (u.symm b) (u.symm.injective.ne hab)
    (h _ (fun h => ha (u.symm_apply_eq.mp h))) (h _ (fun h => hb (u.symm_apply_eq.mp h))) x

section Transfer

variable {ι : Fin 1 ↪ Fin r} {E : MulticurveCutData n 1} (G : A.Gluing ι E)
  (ht : ∀ v, A.boundaryCount v = 3) (he : closed A S (.inr (ι 0)))
  (K : Fin n ⊕ Fin r → Prop) (hv : ∀ v, Valid (K ∘ index A v))
local notation "v₀" => G.vertexMap (source A S (ι 0))
include ht he hv

omit he in
lemma propagate (hi : ∀ i, E.cuspVertex i = v₀ → K (.inl i)) (f : Fin r)
    (hf : closed A S (.inr f)) (h : G.vertexMap (source A S f) = v₀)
    (hle : time A S f ≤ time A S (ι 0)) : K (.inr f) := by
  induction f using WellFounded.induction (measure (time A S)).wf with
  | h f ih =>
    apply third (α := A.Boundary (source A S f)) (ht _) (hv _) (sideSlot A f (out A S f))
    rintro (⟨i, hh⟩|⟨⟨b, s⟩, hh⟩) hne
    · exact hi i ((G.cusp_eq i).trans ((congrArg G.vertexMap hh).trans h))
    have hn : (b, s) ≠ (f, out A S f) :=
      fun h => hne (congrArg Sum.inr (Subtype.ext h))
    obtain ⟨hb, hlt, hs⟩ := toward A S ht hf b s hh hn
    have hnb : b ∉ range ι := by
      rintro ⟨t, rfl⟩
      rw [Subsingleton.elim t 0] at hlt
      exact hle.not_gt hlt
    have hmap (j k : Fin 2) :
        G.vertexMap (A.edgeVertex (b, j)) = G.vertexMap (A.edgeVertex (b, k)) := by
      fin_cases j <;> fin_cases k
      · rfl
      · exact G.deleted_same_vertex b hnb
      · exact (G.deleted_same_vertex b hnb).symm
      rfl
    exact ih b hlt hb ((hmap _ s).trans ((congrArg G.vertexMap hh).trans h)) (hlt.le.trans hle)

theorem transmit (hi : ∀ i, E.cuspVertex i = v₀ → K (.inl i)) : K (.inr (ι 0)) :=
  propagate A S G ht K hv hi _ he rfl le_rfl

end Transfer

end WP.V5.GenuineChildCut.PantsPruning
end
