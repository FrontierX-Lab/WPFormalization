import Papers.WP.Proof.Tight.JointPantsCollapse
import Papers.WP.Proof.Tight.JointPantsPruning
/-! A nonnegative integer cost on labels obeying the triangle
inequality at each trinion controls the retained cuff by the total
cost of the external labels on its pruned side. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.PrunedWeights

open Set Function WP.External PantsVertex PantsPruning

lemma partition {V I : Type*} [Fintype I] [DecidableEq V] (u : Finset V) (f : I → V)
    (w : I → ℕ) :
    (∑ v ∈ u, ∑ i : {i // f i = v}, w i.val) = ∑ i, if f i ∈ u then w i else 0 := by
  calc
    _ = ∑ v ∈ u, ∑ i, if f i = v then w i else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun i => f i = v) (by simp)]
    _ = _ := by
      rw [Finset.sum_comm]
      simp

variable {n r : ℕ} (A : MulticurveCutData n r) (w : Fin n ⊕ Fin r → ℕ)

def around (v : Fin A.components) := ∑ b : A.Boundary v, w (index A v b)

def Triangle : Prop :=
  ∀ v, ∀ b : A.Boundary v, 2 * w (index A v b) ≤ around A w v

lemma incidences (u : Finset (Fin A.components)) :
    (∑ v ∈ u, around A w v) = (∑ i, if A.cuspVertex i ∈ u then w (.inl i) else 0) +
      ∑ f, ∑ s, if A.edgeVertex (f, s) ∈ u then w (.inr f) else 0 := by
  have h (v) : around A w v =
      (∑ i : {i // A.cuspVertex i = v}, w (.inl i.val)) +
      ∑ e : {e // A.edgeVertex e = v}, w (.inr e.val.1) := by
    unfold around MulticurveCutData.Boundary
    rw [Fintype.sum_sum_type]
    rfl
  simp_rw [h]
  rw [Finset.sum_add_distrib, partition u A.cuspVertex (fun i => w (.inl i)),
    partition u A.edgeVertex (fun e => w (.inr e.1)), Fintype.sum_prod_type]

section Sums

variable (S : Fin n → Prop)
  {ι : Fin 1 ↪ Fin r} {E : MulticurveCutData n 1} (G : A.Gluing ι E)
  (ht : ∀ v, A.boundaryCount v = 3) (he : closed A S (.inr (ι 0)))
local notation "v₀" => G.vertexMap (source A S (ι 0))
local notation "U" => Finset.univ.filter (fun v => G.vertexMap v = v₀)
local notation "F" => Finset.univ.filter (fun f : Fin r =>
  f ∉ range ι ∧ G.vertexMap (A.edgeVertex (f, 0)) = v₀)

include ht he

lemma cuffs :
    (∑ f, ∑ s, if A.edgeVertex (f, s) ∈ U then w (.inr f) else 0) =
      w (.inr (ι 0)) + 2 * ∑ f ∈ F, w (.inr f) := by
  have hs := separates A S G ht he
  have hc (f : Fin r) : (∑ s, if A.edgeVertex (f, s) ∈ U then w (.inr f) else 0) =
      (if f = ι 0 then w (.inr f) else 0) +
        2 * (if f ∉ range ι ∧ G.vertexMap (A.edgeVertex (f, 0)) = v₀ then w (.inr f) else 0) := by
    rw [Fin.sum_univ_two]
    by_cases h : f = ι 0
    · subst f
      have hn : ι 0 ∈ range ι := ⟨0, rfl⟩
      unfold source target at *
      generalize out A S (ι 0) = s at *
      fin_cases s <;> simp at hs <;> simp [hn, hs]
    have hn : f ∉ range ι := by
      rintro ⟨t, rfl⟩
      exact h (congrArg ι (Subsingleton.elim _ _))
    simp [h, hn, G.deleted_same_vertex f hn, two_mul]
    split <;> simp
  simp_rw [hc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_filter]
  simp

lemma upper (hw : Triangle A w) :
    2 * (w (.inr (ι 0)) + ∑ f ∈ F, w (.inr f)) ≤ ∑ v ∈ U, around A w v := by
  have h (f) (hf : f ∈ insert (ι 0) F) :
      closed A S (.inr f) ∧ G.vertexMap (source A S f) = v₀ := by
    rcases Finset.mem_insert.mp hf with h|h
    · subst f
      exact ⟨he, rfl⟩
    obtain ⟨_, h₁, h₂⟩ := Finset.mem_filter.mp h
    exact senders A S G ht he _ h₁ h₂
  have hn : ι 0 ∉ F := fun h => (Finset.mem_filter.mp h).2.1 ⟨0, rfl⟩
  rw [← Finset.sum_insert (f := fun f => w (.inr f)) hn, Finset.mul_sum]
  apply Finset.sum_le_sum_of_injOn (source A S)
  · exact fun a ha b hb hh => unique_sender A S ht (h a ha).1 (h b hb).1 hh
  · intro v hv
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h _ hf).2⟩
  · exact fun f _ => hw _ (sideSlot A f (out A S f))
  exact fun _ _ _ => Nat.zero_le _

theorem bound (hw : Triangle A w) :
    w (.inr (ι 0)) ≤ ∑ i, if E.cuspVertex i = v₀ then w (.inl i) else 0 := by
  have h := upper A w S G ht he hw
  rw [incidences, cuffs A w S G ht he] at h
  have hh : (∑ i, if A.cuspVertex i ∈ U then w (.inl i) else 0) =
      ∑ i, if E.cuspVertex i = v₀ then w (.inl i) else 0 := by
    simp [G.cusp_eq]
  rw [hh] at h
  omega

end Sums


open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open PantsCollapse

lemma three {α : Type*} [Fintype α] (h : Fintype.card α = 3) (f : α → ℕ)
    (ht : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → f x ≤ f y + f z) (x : α) :
    2 * f x ≤ ∑ i, f i := by
  let u := (Fintype.equivFin α).trans (finCongr h)
  have hh : ∃ a b : Fin 3, a ≠ b ∧ a ≠ u x ∧ b ≠ u x := by
    generalize u x = y
    revert y
    decide
  obtain ⟨a, b, hab, ha, hb⟩ := hh
  have hy := (fun h => ha (u.symm_apply_eq.mp h) : u.symm a ≠ x)
  have hz := (fun h => hb (u.symm_apply_eq.mp h) : u.symm b ≠ x)
  have h' := u.symm.injective.ne hab
  obtain ⟨e, e₀, e₁, e₂⟩ := ordered_three h x _ _ (Ne.symm hy) (Ne.symm hz) h'
  have hp := ht _ _ _ (Ne.symm hy) (Ne.symm hz) h'
  rw [← Equiv.sum_comp e.symm f, Fin.sum_univ_three, e.symm_apply_eq.mpr e₀.symm,
    e.symm_apply_eq.mpr e₁.symm, e.symm_apply_eq.mpr e₂.symm]
  omega

variable {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val n) (m : ℕ) (i : Fin n)

def word (a : Deck R.val) := Quot.mk (CuspDefect.relation P m) a

def cost (a : Deck R.val) : ℕ := by
  classical
  exact if word P m a = word P m 1 then 0
    else if word P m a = word P m (P.generator i) then 1 else 2

lemma equal_cost {a b} (h : word P m a = word P m b) : cost P m i a = cost P m i b := by
  unfold cost
  split_ifs <;> grind

lemma word_inv (a : Deck R.val) : word P m a⁻¹ = word P m a :=
  Quot.sound (Or.inl ⟨1, Or.inr (by group)⟩)

lemma word_one (a : Deck R.val) : word P m a = word P m 1 ↔
    a ∈ Subgroup.normalClosure (CuspDefect.freeSet P m) := by
  let N := Subgroup.normalClosure (CuspDefect.freeSet P m)
  have hConj (d x : Deck R.val) : (x ∈ N) = (d * x * d⁻¹ ∈ N) := by
    apply propext
    refine ⟨fun h => Subgroup.Normal.conj_mem inferInstance _ h d, fun h => ?_⟩
    have hh := Subgroup.Normal.conj_mem (inferInstance : N.Normal) _ h d⁻¹
    rwa [show d⁻¹ * (d * x * d⁻¹) * (d⁻¹)⁻¹ = x by group] at hh
  have hc (x y : Deck R.val) (h : CuspDefect.relation P m x y) : (x ∈ N) = (y ∈ N) := by
    rcases h with ⟨d, h|h⟩|h
    · rw [h]
      exact hConj d x
    · rw [h, ← hConj, N.inv_mem_iff]
    apply propext
    refine ⟨fun hx => ?_, fun hy => ?_⟩
    · have hr := N.mul_mem (N.inv_mem h) hx
      simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] using hr
    have hr := N.mul_mem h hy
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hr
  constructor
  · intro h
    exact (congrArg (Quot.lift (fun a => a ∈ N) hc) h).mpr (N.one_mem)
  intro h
  exact Quot.sound (Or.inr (by rw [inv_one, mul_one]; exact h))

lemma zero_right {x y : Deck R.val} (h : word P m y = word P m 1) :
    word P m (x * y) = word P m x :=
  Quot.sound (Or.inr (Subgroup.Normal.conj_mem
    (show (Subgroup.normalClosure (CuspDefect.freeSet P m)).Normal from inferInstance)
    _ ((word_one P m _).mp h) x))

lemma zero_left {x y : Deck R.val} (h : word P m x = word P m 1) :
    word P m (x * y) = word P m y :=
  Quot.sound (Or.inr (by rw [mul_assoc, mul_inv_cancel, mul_one]; exact (word_one P m _).mp h))

lemma product_cost {x y z : Deck R.val} (h : x * y * z = 1) :
    cost P m i x ≤ cost P m i y + cost P m i z := by
  have he : word P m x = word P m (y * z) := by
    have hx : x = (y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by rwa [← mul_assoc])
    rw [hx, word_inv]
  by_cases hy : word P m y = word P m 1
  · rw [equal_cost P m i (he.trans (zero_left P m hy))]
    omega
  by_cases hz : word P m z = word P m 1
  · rw [equal_cost P m i (he.trans (zero_right P m hz))]
    omega
  simp only [cost, ite_eq_right hy, ite_eq_right hz]
  split_ifs <;> omega

lemma pants_cost {a b c : Deck R.val} (h : PantsWords a b c) :
    cost P m i a ≤ cost P m i b + cost P m i c := by
  obtain ⟨x, y, z, h, hx, hy, hz⟩ := h
  have ha : word P m a = word P m x := Quot.sound (Or.inl hx)
  have hb : word P m b = word P m y := Quot.sound (Or.inl hy)
  have hc : word P m c = word P m z := Quot.sound (Or.inl hz)
  rw [equal_cost P m i ha, equal_cost P m i hb, equal_cost P m i hc]
  exact product_cost P m i h

open scoped UpperHalfPlane MatrixGroups ENNReal
section Chamber
open FiniteCut.GlobalFactory
variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn
    (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (P₀ : PeripheralSystem R.val n)

local notation "β" => peripheralCuspClassEquiv R.val l P₀
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "v[" c "]" => (componentEquiv l.group κ hi hs hd hf β).symm c
local notation "z[" c "]" => GlobalFactory.lift l.group F (v[c])
local notation "hz[" c "]" => GlobalFactory.lift_mem l.group F (v[c])
local notation "Γ[" c "]" => cutSurface R.val l F (z[c])
local notation "m[" c "]" => orderedNativeMixedLift R l κ hi hs hd hf β c
local notation "hSub[" c "]" => original_finite_cut_deck_inclusion R l F (z[c]) (Γ[c]) (m[c]) rfl
local notation "E[" c "]" => originalPieceCuspWallOrder D c
local notation "ce[" c "]" => (Fintype.equivFin {j : Fin n // (D).cuspVertex j = c}).symm
local notation "be[" c "]" => (Fintype.equivFin {j : Fin r × Fin 2 // (D).edgeVertex j = c}).symm
local notation "Q[" c "]" => orderedNativeMixedCusps R l κ hi hs hd hf β c (ce[c])
local notation "B[" c "]" => orderedNativeMixedBoundary R l κ hi hs hd hf β c (be[c])


local notation "a₀" => nativeReferencePSLAxis R.val l ∘ κ
local notation "w₀" => labels P₀ a₀

set_option maxHeartbeats 1400000 in
-- Index the three meridians of a mixed marked trinion in an arbitrary requested order.
theorem chamber (c : Fin (D).components) (hc : (D).genus c = 0)
    (hn : (D).boundaryCount c = 3) (a b d : (D).Boundary c)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    PantsWords (w₀ (index D c a)) (w₀ (index D c b)) (w₀ (index D c d)) := by
  let u := Fintype.equivFin ((D).Boundary c)
  obtain ⟨e, ea, eb, ed⟩ := ordered_three (α := Fin ((D).boundaryCount c))
    (by rw [Fintype.card_fin, hn]) (u a) (u b) (u d) (u.injective.ne hab)
    (u.injective.ne had) (u.injective.ne hbd)
  let st : Stable 0 3 := by decide
  let P := actualWPPeripheral 0 3 st
  let T := actualWPPants 0 3 st
  let e' := (E[c]).trans e
  let P' := reindexPeripheral P e'
  let T' := WP.V5.CutComponentFamily.reindexReferencePants P e' T
  have hC := native_cofinite_pieceDomain_eq_core R l κ hs hd (z[c]) (hz[c])
  obtain ⟨M, _, _⟩ := original_finite_cut_chamber_restricts_to_actual_mixed_slice
    R l F (z[c]) (Γ[c]) (m[c]) rfl (hz[c]) P₀ (Q[c]) hf
    (orderedCut_simple l.group κ hs) (orderedCut_disjoint l.group κ hd) hC P' (B[c]) T' hc
  let f := markedChamberDeckEmbedding M (hSub[c])
  have hu (x : (D).Boundary c) :
      pslConjugateOrInverse (w₀ (index D c x)) (f (P.generator (e (u x)))) := by
    rcases x with t|t
    · exact original_reference_marked_chamber_cusp_word_reindex R l κ hi hs hd hf P₀ c e P M t
    exact original_reference_marked_chamber_boundary_word_reindex R l κ hi hs hd hf P₀ c e P M t
  have h₀ := hu a
  have h₁ := hu b
  have h₂ := hu d
  rw [ea] at h₀
  rw [eb] at h₁
  rw [ed] at h₂
  exact signed_words P T f h₀ h₁ h₂

theorem native (hT : ∀ c, (D).genus c = 0 ∧ (D).boundaryCount c = 3) (m : ℕ) (i : Fin n) :
    Triangle D (cost P₀ m i ∘ w₀) := by
  intro c x
  have h := hT c
  exact three (α := (D).Boundary c) h.2 (fun y => cost P₀ m i (w₀ (index D c y)))
    (fun a b d hab had hbd => pants_cost P₀ m i
      (chamber R l κ hi hs hd hf P₀ c h.1 h.2 a b d hab had hbd)) x

end Chamber

lemma free (j : Fin n) (h : m ≤ j.val) : cost P m i (P.generator j) = 0 := by
  have hj : word P m (P.generator j) = word P m 1 :=
    (word_one P m _).mpr (Subgroup.subset_normalClosure ⟨j, h, rfl⟩)
  rw [cost, ite_eq_left hj]

lemma positive {a : Deck R.val} (h : word P m a ≠ word P m 1) : 0 < cost P m i a := by
  unfold cost
  rw [ite_eq_right h]
  split <;> decide

lemma inherited (V : Fin n → Prop) [DecidablePred V] (a : Deck R.val)
    (H : cost P m i a ≤ ∑ j, if V j then cost P m i (P.generator j) else 0)
    (h : ∀ j, V j → j = i ∨ m ≤ j.val)
    (hn : word P m a ≠ word P m 1) : V i ∧ word P m a = word P m (P.generator i) := by
  have ho (j : Fin n) (_ : j ∈ Finset.univ) (hj : j ≠ i) :
      (if V j then cost P m i (P.generator j) else 0) = 0 := by
    split
    · rename_i hV
      exact free P m i j ((h j hV).resolve_left hj)
    rfl
  rw [Finset.sum_eq_single i ho (fun h => (h (Finset.mem_univ i)).elim)] at H
  have hp := positive P m i hn
  by_cases hi : V i
  · rw [ite_eq_left hi] at H
    refine ⟨hi, ?_⟩
    by_contra hne
    unfold cost at H
    rw [ite_eq_right hn, ite_eq_right hne] at H
    split at H <;> simp at H
  rw [ite_eq_right hi] at H
  omega

lemma newly_protected (V : Fin n → Prop) [DecidablePred V] (a : Deck R.val)
    (H : cost P (m + 1) i a ≤ ∑ j, if V j then cost P (m + 1) i (P.generator j) else 0)
    (h : ∀ j, V j → j = i ∨ m ≤ j.val)
    (hn : word P m a ≠ word P m 1)
    (hn' : word P (m + 1) a ≠ word P (m + 1) (P.generator i))
    (j : Fin n) (hj : j.val = m) : V j := by
  by_contra hV
  have hs : CuspDefect.freeSet P (m + 1) ⊆ CuspDefect.freeSet P m := by
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, by omega, rfl⟩
  have h₀ : word P (m + 1) a ≠ word P (m + 1) 1 := by
    rw [Ne, word_one]
    exact fun ha => hn ((word_one P m a).mpr (Subgroup.normalClosure_mono hs ha))
  have hm (k : Fin n) (hk : V k) : k = i ∨ m + 1 ≤ k.val := by
    have hne : k ≠ j := fun e => hV (e ▸ hk)
    rcases h k hk with h'|h'
    · exact Or.inl h'
    right
    omega
  exact hn' (inherited P (m + 1) i V a H hm h₀).2

end WP.V5.GenuineChildCut.PrunedWeights
end
