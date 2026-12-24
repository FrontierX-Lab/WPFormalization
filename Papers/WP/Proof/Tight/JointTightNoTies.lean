import Papers.WP.Proof.Tight.JointCuspCrossing
import Papers.WP.Proof.Tight.JointCuspGeneric
import Papers.WP.Proof.Tight.JointTightGoodAxes
import Papers.WP.Proof.Tight.JointTightPointLaw

/-! A cyclic word crossing a nonseparating cuff has a shortest representation
in stable letters. No two successive letters cancel across the edge group. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightNoTies
open Set Function
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Stage1.CoherentLift CuspAlternation

section Algebra
variable {G : Type*} [Group G] (L : Subgroup G) (s : G)

abbrev Letter := Bool × L

def syllable (p : Letter L) : G :=
  (if p.1 then s else s⁻¹) * p.2.val

def spell (w : List (Letter L)) : G := (w.map (syllable L s)).prod

lemma spell_cons (p : Letter L) (w : List (Letter L)) :
    spell L s (p :: w) = syllable L s p * spell L s w := rfl

lemma spell_append (v w : List (Letter L)) :
    spell L s (v ++ w) = spell L s v * spell L s w := by simp [spell]

lemma absorb (w : List (Letter L)) (hw : w ≠ []) (y : L) :
    ∃ w' : List (Letter L), w'.length = w.length ∧ spell L s w' = spell L s w * y.val := by
  cases w using List.reverseRecOn with
  | nil => exact (hw rfl).elim
  | append_singleton w p =>
    refine ⟨w ++ [(p.1, p.2 * y)], by simp, ?_⟩
    rw [spell_append, spell_append]
    simp [spell, syllable, mul_assoc]

def CanSpell (b : G) := ∃ x : L, ∃ w, x.val * spell L s w = b

lemma can_left (x : G) (h : x ∈ L) : CanSpell L s x :=
  ⟨⟨x,h⟩, [], mul_one _⟩

lemma can_mul {a b : G} (ha : CanSpell L s a) (hb : CanSpell L s b) :
    CanSpell L s (a*b) := by
  obtain ⟨x, v, rfl⟩ := ha
  obtain ⟨y, w, rfl⟩ := hb
  by_cases h : v = []
  · subst v
    exact ⟨x*y, w, by simp [spell, mul_assoc]⟩
  obtain ⟨v', _, hv'⟩ := absorb L s v h y
  exact ⟨x, v' ++ w, by rw [spell_append, hv']; group⟩

lemma can_all (hg : L ⊔ Subgroup.zpowers s = ⊤) (b : G) : CanSpell L s b := by
  have hb : b ∈ Subgroup.closure ((L : Set G) ∪ {s}) := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.zpowers_eq_closure, hg]
    exact Subgroup.mem_top _
  suffices he : CanSpell L s b ∧ CanSpell L s b⁻¹ from he.1
  induction hb using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨can_left L s x hx, can_left L s x⁻¹ (L.inv_mem hx)⟩
    obtain rfl : x = s := hx
    exact ⟨⟨1, [(true, 1)], by simp [spell, syllable]⟩,
      ⟨1, [(false, 1)], by simp [spell, syllable]⟩⟩
  | one =>
    have h := can_left L s 1 L.one_mem
    exact ⟨h, by rw [inv_one]; exact h⟩
  | mul x y _ _ hx hy =>
    exact ⟨can_mul L s hx.1 hy.1, by rw [mul_inv_rev]; exact can_mul L s hy.2 hx.2⟩
  | inv x _ hx => exact ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

def Minimal (b : G) (w : List (Letter L)) : Prop :=
  related b (spell L s w) ∧ ∀ v, related b (spell L s v) → w.length ≤ v.length

lemma minimal_exists (hg : L ⊔ Subgroup.zpowers s = ⊤) (b : G)
    (hb : ∀ x ∈ L, ¬ related b x) :
    ∃ p w, Minimal L s b (p :: w) := by
  classical
  have ex : ∃ n, ∃ w : List (Letter L), w.length = n ∧ related b (spell L s w) := by
    obtain ⟨x, w, hw⟩ := can_all L s hg b
    have hne : w ≠ [] := by
      rintro rfl
      apply hb x.val x.property
      rw [← hw]
      simpa [spell] using CuspAlternation.self x.val
    obtain ⟨w', _, hw'⟩ := absorb L s w hne x
    refine ⟨_, w', rfl, ?_⟩
    rw [hw', ← hw]
    exact shift _ _
  obtain ⟨w, hw, hr⟩ := Nat.find_spec ex
  have hm : Minimal L s b w :=
    ⟨hr, fun t ht => hw.trans_le (Nat.find_min' ex ⟨t, rfl, ht⟩)⟩
  cases w with
  | nil => exact (hb 1 L.one_mem hr).elim
  | cons p w => exact ⟨p, w, hm⟩

lemma minimal_rotate {b : G} {p : Letter L} {w : List (Letter L)}
    (h : Minimal L s b (p :: w)) : Minimal L s b (w ++ [p]) := by
  refine ⟨CuspAlternation.trans h.1 ?_, fun t ht => ?_⟩
  · rw [spell_cons, spell_append, spell_cons, show spell L s [] = 1 from rfl, mul_one]
    exact shift _ _
  simpa using h.2 t ht

lemma minimal_pair {b : G} {p q : Letter L} {w : List (Letter L)}
    (hb : ∀ x ∈ L, ¬ related b x) (h : Minimal L s b (p :: q :: w)) :
    syllable L s p * syllable L s q ∉ L := by
  intro hp
  have hr := h.1
  rw [spell_cons, spell_cons, ← mul_assoc] at hr
  by_cases hw : w = []
  · subst w
    rw [show spell L s [] = 1 from rfl, mul_one] at hr
    exact hb _ hp hr
  obtain ⟨w', he, hv⟩ := absorb L s w hw ⟨_, hp⟩
  have ht : related b (spell L s w') := by
    rw [hv]
    exact CuspAlternation.trans hr (shift _ _)
  have hl := h.2 _ ht
  simp [he] at hl

def Through {α : Type*} (r : α → α → Prop) (p : α) : List α → α → Prop
  | [], q => r p q
  | t :: w, q => r p t ∧ Through r t w q

lemma minimal_loop {b : G} (r : Letter L → Letter L → Prop)
    (hr : ∀ p, r p p) (hpq : ∀ p q w, Minimal L s b (p :: q :: w) → r p q)
    (p : Letter L) (w : List (Letter L)) (h : Minimal L s b (p :: w)) :
    Through r p w p := by
  have aux (q : Letter L) (v : List (Letter L)) (u : List (Letter L)) (a : Letter L)
      (h : Minimal L s b (a :: (v ++ q :: u))) : Through r a v q := by
    induction v generalizing u a with
    | nil => exact hpq a q u h
    | cons y v ih =>
      refine ⟨hpq _ _ _ h, ih (u ++ [a]) y ?_⟩
      simpa only [List.cons_append, List.append_assoc] using minimal_rotate L s h
  cases w with
  | nil => exact hr _
  | cons t w =>
    refine ⟨hpq _ _ _ h, aux p w [] t ?_⟩
    exact minimal_rotate L s h
end Algebra

section Geometry

variable {Γ : SurfaceGroup} {a : PSLAxis Γ} {E : CutSides a} (S : NonseparatingSides E)
local notation "L₁" => componentStabilizer a E.left

lemma generates (h : NonseparatingPresentation.{0} S) :
    (L₁) ⊔ Subgroup.zpowers S.stableLetter = ⊤ := by
  let K := (L₁) ⊔ Subgroup.zpowers S.stableLetter
  let f : (L₁) →* K := Subgroup.inclusion le_sup_left
  let s : K := ⟨S.stableLetter,
    (show Subgroup.zpowers S.stableLetter ≤ K from le_sup_right) (Subgroup.mem_zpowers _)⟩
  obtain ⟨φ, hφ, _⟩ := h K f s (fun _ => Subtype.ext rfl)
  have hu := h (Deck Γ) (L₁).subtype S.stableLetter (fun _ => rfl)
  have hs : K.subtype.comp φ = MonoidHom.id _ := hu.unique
    ⟨congrArg Subtype.val hφ.1, fun v => congrArg Subtype.val (hφ.2 v)⟩
    ⟨rfl, fun _ => rfl⟩
  apply top_unique
  intro b _
  have hb : (φ b).val = b := DFunLike.congr_fun hs b
  exact hb ▸ (φ b).property

def before (p : Letter (L₁)) : Deck Γ := if p.1 then 1 else S.stableLetter⁻¹
def after (p : Letter (L₁)) : Deck Γ := if p.1 then S.stableLetter * p.2.val else p.2.val

lemma no_cancellation (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group]
    [IsCancelSMul l.group ℍ] {b : Deck Γ} (hb : CuspCrossing.Crosses a E b)
    (p q : Letter (L₁)) (w : List (Letter (L₁)))
    (h : Minimal (L₁) S.stableLetter b (p :: q :: w))
    (hpq : p.1 ≠ q.1) :
    ¬ Commute a.deck (after S p * before S q) := by
  intro hc
  have he := CuspCrossing.edge_of_commute a E l _ hc
  have hn : ∀ x ∈ (L₁), ¬ related b x := fun x hx hr => hb ⟨x, hr, Or.inl hx⟩
  apply minimal_pair (L₁) S.stableLetter hn h
  cases hp : p.1 <;> cases hq : q.1
  · exact (hpq (hp.trans hq.symm)).elim
  · have hx : p.2.val ∈ wallStabilizer a := by simpa [after, before, hp, hq] using he
    have hu := S.conjugateEdgeLeft ⟨_, hx⟩
    simpa only [syllable, hp, hq, Bool.false_eq_true, ↓reduceIte, mul_assoc] using
      (L₁).mul_mem hu q.2.property
  · have hx := E.edgeLeft he
    simpa only [syllable, after, before, hp, hq, Bool.false_eq_true, ↓reduceIte, mul_assoc] using
      (L₁).mul_mem hx q.2.property
  exact (hpq (hp.trans hq.symm)).elim

end Geometry
end WP.V5.GenuineChildCut.TightNoTies
end

/-! Twist signs may vary along a closed curve. Clearing one exponential
per letter leaves a rank-one matrix whose row and column record the sign. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightNoTies
open Set Polynomial
open scoped MatrixGroups Polynomial
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCollar (diagonal_val diagonal_inv)
open WP.V5.BoundaryRelabelProposal
open CuspTwist (Mat atValue at_mul at_one)

section Evaluation
variable {α : Type*} (U V : α → SL(2, ℝ)) (s : α → Bool)

def side (p : α) : Fin 2 := if s p then 1 else 0

def factor (t : ℝ) (p : α) : SL(2, ℝ) :=
  U p * diagonal (if s p then t else -t) * V p

def cleared (p : α) : Mat ℝ[X] := fun i j =>
  if s p then C (U p i 0 * V p 0 j) * Polynomial.X ^ 2 + C (U p i 1 * V p 1 j)
  else C (U p i 0 * V p 0 j) + C (U p i 1 * V p 1 j) * Polynomial.X ^ 2

def matrix (w : List α) := (w.map (cleared U V s)).prod

def holonomy (w : List α) (t : ℝ) := (w.map (factor U V s t)).prod

lemma at_exp (t : ℝ) (p : α) :
    atValue (Real.exp (t / 2)) (cleared U V s p) =
      Real.exp (t / 2) • (factor U V s t p).val := by
  ext i j
  cases h : s p <;>
    simp [atValue, cleared, factor, h, diagonal_val, Matrix.mul_apply, Fin.sum_univ_two,
      show -t / 2 = -(t / 2) by ring, Real.exp_neg] <;> field_simp

lemma at_exp_word (w : List α) (t : ℝ) :
    atValue (Real.exp (t / 2)) (matrix U V s w) =
      Real.exp (t / 2) ^ w.length • (holonomy U V s w t).val := by
  unfold matrix holonomy
  induction w with
  | nil => simp [at_one]
  | cons p w ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, at_mul, at_exp, ih,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, List.length_cons, pow_succ',
      Matrix.SpecialLinearGroup.coe_mul]

lemma at_zero (p : α) (i j : Fin 2) :
    atValue 0 (cleared U V s p) i j = U p i (side s p) * V p (side s p) j := by
  cases h : s p <;> simp [atValue, cleared, side, h]

lemma rank_one (p : α) (A B : Mat ℝ) (i j : Fin 2) :
    (A * (atValue 0 (cleared U V s p) * B)) i j =
      (A * (U p).val) i (side s p) * ((V p).val * B) (side s p) j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, at_zero]
  ring

def Adjacent (p q : α) : Prop := ((V p).val * (U q).val) (side s p) (side s q) ≠ 0

lemma product_ne_zero (p : α) (w : List α) (q : α)
    (h : Through (Adjacent U V s) p w q) :
    ((V p).val * (atValue 0 (matrix U V s w) * (U q).val)) (side s p) (side s q) ≠ 0 := by
  induction w generalizing p with
  | nil =>
    rw [show matrix U V s [] = 1 by simp [matrix], at_one, one_mul]
    exact h
  | cons a w ih =>
    change ((V p).val * (atValue 0 (cleared U V s a * matrix U V s w) *
      (U q).val)) (side s p) (side s q) ≠ 0
    rw [at_mul, Matrix.mul_assoc (atValue 0 _) _ _, rank_one]
    exact mul_ne_zero h.1 (ih a h.2)

def tracePoly (w : List α) := (matrix U V s w) 0 0 + (matrix U V s w) 1 1

lemma trace_constant (p : α) (w : List α)
    (h : Through (Adjacent U V s) p w p) : eval 0 (tracePoly U V s (p :: w)) ≠ 0 := by
  rw [tracePoly, eval_add]
  change atValue 0 (cleared U V s p * matrix U V s w) 0 0 +
    atValue 0 (cleared U V s p * matrix U V s w) 1 1 ≠ 0
  rw [at_mul]
  apply ne_of_eq_of_ne _ (product_ne_zero U V s p w p h)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, at_zero]
  ring

lemma trace_exp (w : List α) (t : ℝ) :
    eval (Real.exp (t / 2)) (tracePoly U V s w) = Real.exp (t / 2) ^ w.length *
      Matrix.trace (holonomy U V s w t).val := by
  rw [tracePoly, eval_add, Matrix.trace_fin_two, mul_add]
  change atValue (Real.exp (t / 2)) (matrix U V s w) 0 0 +
    atValue (Real.exp (t / 2)) (matrix U V s w) 1 1 = _
  simp [at_exp_word]

theorem trace_finite (w : List α) (hw : w ≠ [])
    (h : ∀ p v, w = p :: v → Through (Adjacent U V s) p v p) (r : ℝ) :
    Set.Finite {t : ℝ | |Matrix.trace (holonomy U V s w t).val| = r} := by
  let P := tracePoly U V s w ^ 2 - C (r ^ 2) * Polynomial.X ^ (2 * w.length)
  have hp : P ≠ 0 := by
    intro he
    have he' := congrArg (eval (0 : ℝ)) he
    have hw' : w.length ≠ 0 := by simpa using hw
    have hz : 2 * w.length ≠ 0 := mul_ne_zero (by decide) hw'
    cases w with
    | nil => exact hw rfl
    | cons p v => exact trace_constant U V s p v (h p v rfl) (by simpa [P, zero_pow hz] using he')
  have hi : Function.Injective (fun t : ℝ => Real.exp (t / 2)) :=
    fun _ _ he => by linarith only [Real.exp_injective he]
  apply ((finite_setOfPred_isRoot hp).preimage hi.injOn).subset
  intro t ht
  change eval (Real.exp (t / 2)) P = 0
  change |Matrix.trace (holonomy U V s w t).val| = r at ht
  simp only [P, eval_sub, eval_pow, eval_mul, eval_C, eval_X, trace_exp, ← ht,
    sq_abs, mul_pow, mul_comm 2 w.length, pow_mul]
  ring

theorem length_finite (w : List α) (hw : w ≠ [])
    (h : ∀ p v, w = p :: v → Through (Adjacent U V s) p v p)
    (hA : ∀ t : ℝ, 2 < |Matrix.trace (holonomy U V s w t).val|) (r : ℝ) :
    Set.Finite {t : ℝ | translationLength (holonomy U V s w t) = r} := by
  refine (trace_finite U V s w hw h (2 * Real.cosh (r / 2))).subset ?_
  intro t ht
  change translationLength (holonomy U V s w t) = r at ht
  change |Matrix.trace (holonomy U V s w t).val| = _
  rw [← ht, translationLength_eq_arcosh _ (hA t), mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.cosh_arcosh (by linarith [hA t])]
  ring

end Evaluation
end WP.V5.GenuineChildCut.TightNoTies
end

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightNoTies

open Set Function
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.BasedCarrier
open WP.V5.Stage1.CoherentLift
open WP.V5.RootedHolonomy.PositiveFrame
open WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicThin (commute_diagonal_matrices)
open WP.V5.BoundaryRelabelProposal CuspAlternation WP.V5.Local.CoreMarking WP.V5.Local.WordMinimum
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicMargulis

/-- If either diagonal entry vanishes, the conjugate of the normalized
translation fixes one endpoint and hence both. Freeness excludes a flip. -/
lemma nonzero_diag (G : Subgroup SL(2, ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]
    (d : ℝ) (hd : 0 < d) (hs : diagonal d ∈ G ∨ -diagonal d ∈ G)
    (B : SL(2, ℝ)) (hb : B ∈ G) (i : Fin 2) : B i i ≠ 0 := by
  have hmem : B * diagonal d * B⁻¹ ∈ G ∨ -(B * diagonal d * B⁻¹) ∈ G := by
    rcases hs with h|h
    · exact Or.inl (G.mul_mem (G.mul_mem hb h) (G.inv_mem hb))
    apply Or.inr
    simpa only [mul_neg, neg_mul] using G.mul_mem (G.mul_mem hb h) (G.inv_mem hb)
  have hiff := offDiagonal_zero_iff_of_signed_diagonal_mem G d hd.ne' hs _ hmem
  have h01 : diagonal d 0 1 = 0 := by simp [diagonal_val]
  have h10 : diagonal d 1 0 = 0 := by simp [diagonal_val]
  have hdif : diagonal d 0 0 ≠ diagonal d 1 1 := by
    intro h
    have he : Real.exp (d/2) = Real.exp (-(d/2)) := by
      simpa [diagonal_val, Real.exp_neg] using h
    linarith only [Real.exp_injective he, hd]
  obtain ⟨_, h₁, h₂, _⟩ := conjugate_diagonal_entries (diagonal d) B h01 h10
  intro h
  have hm : (B * diagonal d * B⁻¹) 0 1 = 0 := by
    fin_cases i
    · rw [h₁]; simp [show B 0 0 = 0 from h]
    · apply hiff.mpr
      rw [h₂]; simp [show B 1 1 = 0 from h]
  have hzero := diagonal_of_conjugate_diagonal _ _ h01 h10 hdif
    (trace_ne_zero_of_free G B hb) hm (hiff.mp hm)
  have hdet := B.property
  rw [Matrix.det_fin_two, hzero.1] at hdet
  fin_cases i
  · simp [show B 0 0 = 0 from h] at hdet
  · simp [show B 1 1 = 0 from h] at hdet

set_option maxHeartbeats 2400000 in
-- Normalize the physical family once and check the leading coefficient at every junction.
theorem nonseparating_finite
    {R : CofiniteSurfaceGroup} {n : ℕ} {P₀ : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (A : PSLAxis R.val) (E : CutSides A) (S : NonseparatingSides E)
    (rho : BorderedWP.MarkedRepresentation P₀ L) (tau : ℝ → Representation R)
    (P : SL(2, ℝ)) (hP : NormalizesImageAxis rho.val A.deck P)
    (hTw : ∀ t, ∃ F, NonseparatingTwistRelation S rho.val (tau t) F t)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hS : NonseparatingPresentation.{0} S) (b : Deck R.val) (hB : CuspCrossing.Crosses A E b)
    (hAxial : ∀ t, IsAxial ((tau t).hom b)) (d : ℝ) :
    Set.Finite {t : ℝ | physicalLength ((tau t).hom b) = d} := by
  let a := A.deck
  let ℓ := physicalLength (rho.val.hom a)
  let Γ := rho.val.hom.range
  let : DiscreteTopology Γ := rho.property.discrete
  let L₀ := classicalLift Γ rho.property.torsionFree
  let : DiscreteTopology L₀.group := lift_discrete Γ L₀
  let G := conjugatedGroup L₀.group P
  let : DiscreteTopology G := conjugatedGroup_discrete L₀.group P
  let R₀ (c : Deck R.val) : Γ := ⟨rho.val.hom c,⟨c,rfl⟩⟩
  let s (c : Deck R.val) : L₀.group := L₀.equivalence.symm (R₀ c)
  let M (c : Deck R.val) : SL(2, ℝ) := P⁻¹ * (s c : SL(2, ℝ)) * P
  have hMFrame (c) : P * M c * P⁻¹ = (s c : SL(2, ℝ)) := by dsimp only [M]; group
  have hMem (c) : M c ∈ G := by
    exact (mem_conjugatedGroup _ _ _).mpr ((hMFrame c).symm ▸ (s c).property)
  have hProj (c) : projectInFrame P (M c) = rho.val.hom c := by
    change project (P*M c*P⁻¹) = _
    rw [hMFrame]
    change (QuotientGroup.mk (s c : SL(2, ℝ)) : PSL2) = _
    rw [L₀.projects]
    change (L₀.equivalence (L₀.equivalence.symm (R₀ c)) : PSL2) = _
    rw [L₀.equivalence.apply_symm_apply]
  have hDiag (t) : projectInFrame P (diagonal t) = physicalAxisTranslation P t := rfl
  have hSame : project (diagonal ℓ) = project (M a) := by
    apply (MulAut.conj (project P)).injective
    rw [← projectInFrame_eq,← projectInFrame_eq,hDiag,hProj]
    exact hP.2.symm
  have hSL : diagonal ℓ ∈ G ∨ -diagonal ℓ ∈ G := by
    rcases sl_mk_eq_sign (diagonal ℓ) (M a) hSame with he | he
    · exact Or.inl (he.symm ▸ hMem a)
    · have he' : -diagonal ℓ = M a := by rw [he,neg_neg]
      exact Or.inr (he'.symm ▸ hMem a)
  let : IsCancelSMul Γ ℍ := native_free_of_torsionFree Γ rho.property.torsionFree
  let : IsCancelSMul L₀.group ℍ := lift_free Γ L₀
  let : IsCancelSMul G ℍ := conjugatedGroup_free L₀.group P
  have hNonzero (c : Deck R.val) (hc : ¬ Commute a c) (B : SL(2, ℝ))
      (hG : B ∈ G) (hPr : projectInFrame P B = rho.val.hom c) :
      B 0 1 ≠ 0 ∧ B 1 0 ≠ 0 := by
    have he := offDiagonal_zero_iff_of_signed_diagonal_mem G ℓ hP.1.ne' hSL B (Or.inl hG)
    have hboth : ¬ (B 0 1 = 0 ∧ B 1 0 = 0) := by
      intro hz
      have hD : diagonal ℓ 0 1 = 0 ∧ diagonal ℓ 1 0 = 0 := by simp [diagonal_val]
      have hMat := commute_diagonal_matrices (diagonal ℓ) B hD hz
      have hPSL := hMat.map (projectInFrame P)
      rw [hDiag, hPr, ← hP.2] at hPSL
      exact hc (rho.property.faithful (by simpa only [map_mul] using hPSL.eq))
    exact ⟨fun h => hboth ⟨h, he.mp h⟩, fun h => hboth ⟨he.mpr h, h⟩⟩
  let Y := componentStabilizer A E.left
  let U (p : Letter Y) := M (before S p)
  let V (p : Letter Y) := M (after S p)
  let σ : Letter Y → Bool := Prod.fst
  have hn : ∀ x ∈ Y, ¬ related b x := fun x hx hr => hB ⟨x, hr, Or.inl hx⟩
  obtain ⟨p, w, hw⟩ := minimal_exists Y S.stableLetter (generates S hS) b hn
  have hJ (v u : Letter Y) : V v * U u ∈ G := G.mul_mem (hMem _) (hMem _)
  have hSameSide (v u : Letter Y) (he : v.1 = u.1) : Adjacent U V σ v u := by
    have hs : side σ v = side σ u := by simp [side, σ, he]
    rw [Adjacent, hs]
    exact nonzero_diag G ℓ hP.1 hSL _ (hJ v u) _
  have hThrough : Through (Adjacent U V σ) p w p := by
    apply minimal_loop Y S.stableLetter _ (fun v => hSameSide v v rfl) _ p w hw
    intro v u z hz
    by_cases h : v.1 = u.1
    · exact hSameSide v u h
    have hp : projectInFrame P (V v * U u) = rho.val.hom (after S v * before S u) := by
      rw [map_mul, show projectInFrame P (V v) = _ from hProj (after S v),
        show projectInFrame P (U u) = _ from hProj (before S u), map_mul]
    have hne := hNonzero _ (no_cancellation S l hB v u z hz h) _ (hJ v u) hp
    change (V v * U u) (side σ v) (side σ u) ≠ 0
    cases hv : v.1 <;> cases hu : u.1
    · exact (h (hv.trans hu.symm)).elim
    · simpa only [side, σ, hv, hu, Bool.false_eq_true, ↓reduceIte] using hne.1
    · simpa only [side, σ, hv, hu, Bool.false_eq_true, ↓reduceIte] using hne.2
    exact (h (hv.trans hu.symm)).elim
  have hFactor (t : ℝ) (v : Letter Y) :
      projectInFrame P (factor U V σ t v) = (tau t).hom (syllable Y S.stableLetter v) := by
    obtain ⟨F, hTw'⟩ := hTw t
    have hT := actual_twist_translation_eq_of_normalizations F P ℓ hP.1
      (hTw'.1.2.symm.trans hP.2) t
    have hY : (tau t).hom v.2.val = rho.val.hom v.2.val := hTw'.2.1 v.2
    have hX := hTw'.2.2
    rw [hT] at hX
    rw [factor, map_mul, map_mul, show projectInFrame P (U v) = _ from hProj (before S v),
      show projectInFrame P (V v) = _ from hProj (after S v)]
    cases hv : v.1
    · simp only [σ, hv, Bool.false_eq_true, ↓reduceIte, before, after, syllable, map_mul,
        map_inv, hX, hY, mul_inv_rev, ← diagonal_inv, hDiag]
    · simp only [σ, hv, ↓reduceIte, before, after, syllable, map_mul, map_one, hX, hY, hDiag,
        one_mul, mul_assoc]
  have hWord (t : ℝ) (v : List (Letter Y)) :
      projectInFrame P (holonomy U V σ v t) = (tau t).hom (spell Y S.stableLetter v) := by
    induction v with
    | nil => simp [holonomy, spell]
    | cons u v ih =>
      change projectInFrame P (factor U V σ t u * holonomy U V σ v t) = _
      rw [map_mul, hFactor, ih, spell_cons, map_mul]
  let W := holonomy U V σ (p :: w)
  obtain ⟨q, hq⟩ := hw.1
  have hRel (t) : projectInFrame P (W t) =
      (tau t).hom q * (tau t).hom b * ((tau t).hom q)⁻¹ := by
    rw [show projectInFrame P (W t) = _ from hWord t (p :: w), hq, map_mul, map_mul, map_inv]
  have hHyp (t) : 2 < |Matrix.trace (W t).val| := by
    have hAx : IsAxial (projectInFrame P (W t)) := by
      rw [hRel]
      exact WP.V5.Local.CuspLabels.isAxial_conjugate (hAxial t) _
    change IsAxial (project (P * W t * P⁻¹)) at hAx
    have hTrace := (isAxial_mk_iff (P * W t * P⁻¹)).mp hAx
    rwa [trace_conjugate] at hTrace
  have hLen (t) : translationLength (W t) = physicalLength ((tau t).hom b) := by
    rw [← translationLength_conjugate (W t) P]
    change physicalLength (projectInFrame P (W t)) = _
    rw [hRel, physicalLength_conjugate]
  have hCross : ∀ a v, p :: w = a :: v → Through (Adjacent U V σ) a v a := by
    rintro a v he
    exact (List.cons.inj he).1 ▸ (List.cons.inj he).2 ▸ hThrough
  apply (length_finite U V σ (p :: w) (by simp) hCross hHyp d).subset
  intro t ht
  exact (hLen t).trans ht

end WP.V5.GenuineChildCut.TightNoTies
end

/-! Almost-everywhere distinct lengths on the full marked catalogue,
including curves crossing a nonseparating normalized cuff multiple times. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightNoTies
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

open CuspChoice

section Chart

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  {M : GeometricMarkingGroup P} {E : ReferencePants R P g} {L : Fin n → ℝ}
  (C : MeasurablePhysicalFNCoordinates E L) (B : BorderedWP.InversePrecompositionAction P L M)
  (i : Fin (pantsDimension g n))

local notation "X" => BorderedWP.MarkedClass P L
open CuspTie

set_option maxHeartbeats 1500000 in
-- The other axis need only be simple, and may have a different cut descriptor.
include B in
theorem crossing (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group]
    [IsCancelSMul l.group ℍ] (hS : ¬ SeparatingPresentation.{0} (E.sides i))
    (a : PSLAxis R.val) (c : Cycle P) (ha : referenceUnorientedWord a.deck = c.val)
    (hc : CuspCrossing.Crosses (E.axis i) (E.sides i) a.deck) :
    ∀ᵐ x ∂C.measure, radius C i x ≠ cycleLength x c := by
  have hr : Measurable (radius C i) := (measurable_pi_apply i).comp
    (measurable_fst.comp (measurable_subtype_coe.comp C.chart.measurable))
  rw [ae_iff]
  simp only [ne_eq, not_not]
  apply chart_null C i _ (measurableSet_eq_fun hr (measurable_cycleLength c))
  intro x _
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep x
  have hx : BorderedWP.toMarkedClass ρ = x := hρ
  choose τ hτ using C.physicalTwists ρ i
  obtain ⟨_, h | ⟨S, hS', _⟩⟩ := hτ 0
  · exact (hS h.1).elim
  have hs (t) : ∃ F, NonseparatingTwistRelation S ρ.val (τ t).val F t := by
    obtain ⟨F, h | ⟨T, _, h⟩⟩ := hτ t
    · exact (hS h.1).elim
    exact ⟨F, nonseparatingTwistRelation_change_stableLetter T S _ _ _ _ h⟩
  obtain ⟨A, hA⟩ := hs 0
  have hf := nonseparating_finite (E.axis i) (E.sides i) S ρ (fun t => (τ t).val)
    A hA.1 hs l hS' _ hc (fun t => CuspMinimum.axial B (τ t) a 1) (radius C i x)
  apply hf.subset
  intro t ht
  have he : twist C i x t = BorderedWP.toMarkedClass (τ t) := by
    apply C.chart.injective
    rw [twist, C.chart.apply_symm_apply, ← hx, C.actualTwist _ _ _ _ (hτ t)]
  change radius C i (twist C i x t) = _ at ht
  rw [twist_radius, he, cycleLength_interior (τ t) c (CuspBounds.interior a c ha),
    ← ha, referenceWordLength_mk] at ht
  exact ht.symm

end Chart
variable {g n : ℕ} (hs : Stable g n) (Slices : ClassicalBorderedSlices W₀)
  (L : Fin n → ℝ) (hL : ∀ j, 0 ≤ L j)

local notation "S₀" => (W₀).typeData g n hs
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "N₀" => Slices.typeSource g n hs
local notation "M₀" => (S₀).markingGroup
local notation "μ₀" => BorderedWP.markedFNMeasure ((N₀).family.coordinates L hL)
local notation "B₀" => (N₀).family.action L hL

set_option maxHeartbeats 2100000 in
-- Compare the fixed physical slot to the countable catalogue of all simple cycles.
theorem measured (l : SL2Lift (Deck (R₀).val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E L)
    (i : Fin (pantsDimension g n))
    (hC : C.measure = (μ₀)) :
    ∀ᵐ x ∂(μ₀), ∀ c : Cycle (P₀), (¬ ∃ r, boundary (P₀) r = c) →
      radius C i x = cycleLength x c → referenceUnorientedWord (E.axis i).deck = c.val := by
  by_cases hS : SeparatingPresentation.{0} (E.sides i)
  · exact CuspGeneric.measured hs Slices L hL l E C i hC hS
  apply ae_all_iff.mpr
  intro c
  by_cases hc : ∃ r, boundary (P₀) r = c
  · exact Filter.Eventually.of_forall fun _ h => (h hc).elim
  rcases c.property with ⟨r, hr⟩ | ⟨b, hb, hb'⟩
  · exact (hc ⟨r, Subtype.ext hr⟩).elim
  by_cases h : CuspCrossing.Crosses (E.axis i) (E.sides i) b.deck
  · have ht := crossing C (B₀) i l hS b c hb h
    rw [hC] at ht
    exact ht.mono fun _ hx _ he => (hx he).elim
  rcases CuspStays.dichotomy l E i b h with h | h
  · have hp := CuspMeasured.disjoint hs Slices L hL l (E.axis i) b (E.simple i) hb' h
    filter_upwards [hp] with x hx
    intro _ he
    obtain ⟨ρ, hρ⟩ := Quot.exists_rep x
    have heq : BorderedWP.toMarkedClass ρ = x := hρ
    rw [← heq, cycleLength_interior ρ c hc, ← hb, referenceWordLength_mk] at he
    exact (hx ρ hρ ((C.actualLength ρ i).symm.trans he)).elim
  exact Filter.Eventually.of_forall fun _ _ _ => (Quot.sound h).trans hb

section Transfer

variable {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
  {M : GeometricMarkingGroup P} {T : ReferencePants R P g} {A : Fin n → ℝ}
  (C : MeasurablePhysicalFNCoordinates T A) (B : BorderedWP.InversePrecompositionAction P A M)
  (i : Fin (pantsDimension g n))

local notation "X" => BorderedWP.MarkedClass P A
open CuspGeneric
set_option maxHeartbeats 1800000 in
-- A change of the measurable section acts on the complete simple catalogue.
include B in
theorem detect (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group]
    [IsCancelSMul l.group ℍ] (x y : X) (hx : Generic C i x)
    (k : MappingClass P M) (hk : BorderedWP.move P A B k y = x)
    (c : Cycle P) (hc : ¬ ∃ r, boundary P r = c) (he : radius C i x = cycleLength y c) :
    k • TightMark.code c = referenceWordClass (T.axis i).deck := by
  rcases c.property with ⟨t, ht⟩ | ⟨b, hb, hb'⟩
  · exact (hc ⟨t, Subtype.ext ht⟩).elim
  let _ := M.inner_normal
  obtain ⟨d, hd⟩ := QuotientGroup.mk_surjective k
  have hd' : mappingClassOf P M d = k := hd
  let j : Fin 1 ↪ Fin (pantsDimension g n) :=
    ⟨fun _ => i, fun t u _ => Subsingleton.elim t u⟩
  let p : Fin 1 → PSLAxis R.val := fun _ => b
  have hp : IsSimpleCut R.val p :=
    ⟨fun _ => hb', fun r s h => (h (Subsingleton.elim r s)).elim⟩
  obtain ⟨D', hD, _⟩ := exists_actual_reference_pants_extending_simple_cut R l P T p hp j
  obtain ⟨D'', hD'⟩ := exists_actual_geometric_marking_pants_image l D' d.val
    ((M.geometric_mem d.val).mp d.property)
  have hw : (D''.axis i).deck = d.val b.deck := by
    rw [hD']
    exact congrArg (fun a : PSLAxis R.val => d.val a.deck) (hD 0)
  let c' : Cycle P :=
    ⟨referenceUnorientedWord (D''.axis i).deck, Or.inr ⟨D''.axis i, rfl, D''.simple i⟩⟩
  have hi : ¬ ∃ r, boundary P r = c' := CuspBounds.interior (D''.axis i) c' rfl
  have ht : cycleLength x c' = cycleLength y c := by
    obtain ⟨ρ, hρ⟩ := Quot.exists_rep y
    have hy : BorderedWP.toMarkedClass ρ = y := hρ
    change B.action.smul k y = x at hk
    rw [← hk, ← hy, ← hd', B.on_representatives, cycleLength_interior _ c' hi,
      cycleLength_interior ρ c hc, ← hb, referenceWordLength_mk]
    change physicalLength (ρ.val.hom (d.val.symm (D''.axis i).deck)) = _
    rw [hw, MulEquiv.symm_apply_apply]
    rfl
  have h := hx c' hi (he.trans ht.symm)
  change referenceUnorientedWord (T.axis i).deck =
    referenceUnorientedWord (D''.axis i).deck at h
  rw [hw] at h
  unfold TightMark.code
  rw [← hb, ← hd']
  change mappingClassOf P M d • referenceWordClass b.deck = _
  rw [markingClassOf_referenceWordClass]
  exact ((referenceWordClass_eq_iff _ _).mpr
    (pslConjugateOrInverse_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact h))).symm

end Transfer

set_option maxHeartbeats 2200000 in
-- Transport both labels by the very same geometric marking.
theorem marked (l : SL2Lift (Deck (R₀).val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] :
    ∀ᵐ x ∂(μ₀), ∀ c d : Cycle (P₀), (¬ ∃ r, boundary (P₀) r = c) →
      (¬ ∃ r, boundary (P₀) r = d) → cycleLength x c = cycleLength x d → c = d := by
  apply ae_all_iff.mpr
  intro c
  by_cases hc : ∃ r, boundary (P₀) r = c
  · exact Filter.Eventually.of_forall fun _ _ h => (h hc).elim
  obtain ⟨b, rfl⟩ := CuspAxisTest.represent c hc
  let t : Fin 1 → PSLAxis (R₀).val := fun _ => b.val
  have ht : IsSimpleCut (R₀).val t :=
    ⟨fun _ => b.property, fun i j h => (h (Subsingleton.elim i j)).elim⟩
  obtain ⟨E, C, j, q, hC, _, hq⟩ := CuspAdapted.exists_chart hs Slices L hL l t ht
  have hh := measured hs Slices L hL l E C (j 0) hC
  have hm := ((N₀).family.charts L hL).marked_invariant q
  rw [← hm.map_eq] at hh
  filter_upwards [ae_of_ae_map hm.measurable.aemeasurable hh] with x hx
  intro d _ hd he
  apply TightMark.injective
  apply (MulAction.injective q)
  refine (show q • TightMark.code (CuspAxisTest.cycle (P₀) b) =
    referenceWordClass (E.axis (j 0)).deck from hq 0).trans ?_
  symm
  refine detect C (B₀) (j 0) l _ x hx q rfl d hd ?_
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep x
  have hy : BorderedWP.toMarkedClass ρ = x := hρ
  rw [← he, ← hy, CuspMeasured.translate C (B₀) (j 0) q _ (hq 0),
    CuspAxisTest.length_eq]
  rfl

set_option maxHeartbeats 2200000 in
-- The chosen measurable section need not coincide with a particular chart's local inverse.
theorem moduli (hW : (N₀).family.measure L hL = actualWPStableMeasure g n hs L hL)
    (Q : BorderedWP.MarkedClass (P₀) L → Prop)
    (hM : MeasurableSet {x | Q x}) (hQ : ∀ᵐ x ∂(μ₀), Q x) :
    ∀ᵐ X ∂actualWPModuliMeasure g n L, Q (marking g n L X) := by
  let π := BorderedWP.forgetMarking (P₀) L
  let ν := (N₀).family.measure L hL
  let e := actualWPStableModuliEquiv g n L hs hL
  let s := (exists_marking g n hs L hL).choose
  let σ := s ∘ e.symm
  have hσ : Measurable σ :=
    (exists_marking g n hs L hL).choose_spec.1.comp e.symm.measurable
  have hr (y) : π (σ y) = y :=
    ((exists_marking g n hs L hL).choose_spec.2 _).trans (e.apply_symm_apply y)
  let O := (N₀).family.charts L hL
  let _ : Countable (MappingClass (P₀) (M₀)) := (S₀).sourceMarkingGroup_countable
  have hall : ∀ᵐ x ∂(μ₀), ∀ k : MappingClass (P₀) (M₀), Q (BorderedWP.move (P₀) L (B₀) k x) := by
    apply ae_all_iff.mpr
    intro k
    apply ae_of_ae_map (O.marked_invariant k).measurable.aemeasurable
    rwa [(O.marked_invariant k).map_eq]
  have hν : ∀ᵐ y ∂ν, Q (σ y) := by
    rw [← Measure.restrict_univ (μ := ν), ← O.cover, ae_restrict_iUnion_iff]
    intro i
    rw [O.measure_eq i]
    apply Measure.ae_smul_measure
    apply (ae_map_iff (p := fun y => Q (σ y))
      (BorderedWP.measurable_forgetMarking (P₀) L).aemeasurable (hσ hM)).mpr
    apply ae_restrict_of_ae
    filter_upwards [hall] with x hx
    obtain ⟨k, hk⟩ := ((B₀).orbit_fibres x (σ (π x))).mp (hr (π x)).symm
    exact (show BorderedWP.move (P₀) L (B₀) k x = σ (π x) from hk) ▸ hx k
  have hm : (actualWPModuliMeasure g n L).map e = ν :=
    (map_actualWPStableModuliEquiv g n L hs hL).trans hW.symm
  rw [← hm] at hν
  filter_upwards [ae_of_ae_map e.measurable.aemeasurable hν] with X hX
  change Q (s (e.symm (e X))) at hX
  rw [e.symm_apply_apply] at hX
  exact hX

set_option maxHeartbeats 2000000 in
-- A pair is fixed before passing to the countable intersection, so its tie is Borel.
include hL in
theorem original :
    ∀ᵐ X ∂actualWPModuliMeasure g n L, ∀ c d : Cycle (P₀),
      (¬ ∃ r, boundary (P₀) r = c) → (¬ ∃ r, boundary (P₀) r = d) →
      cycleLength (marking g n L X) c = cycleLength (marking g n L X) d → c = d := by
  obtain ⟨S, hS⟩ := exists_actual_canonical_positive_WP_bordered_slices
    jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
  let l := classicalLift (Deck (R₀).val) (R₀).val.property.2
  let _ : DiscreteTopology l.group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  have h := marked hs S L hL l
  apply ae_all_iff.mpr
  intro c
  apply ae_all_iff.mpr
  intro d
  by_cases hc : ∃ r, boundary (P₀) r = c
  · exact Filter.Eventually.of_forall fun _ f => (f hc).elim
  by_cases hd : ∃ r, boundary (P₀) r = d
  · exact Filter.Eventually.of_forall fun _ _ f => (f hd).elim
  by_cases hcd : c = d
  · exact Filter.Eventually.of_forall fun _ _ _ _ => hcd
  have he := moduli hs S L hL (hS g n hs L hL).1
    (fun x => cycleLength x c ≠ cycleLength x d)
    (measurableSet_eq_fun (measurable_cycleLength c) (measurable_cycleLength d)).compl
    (h.mono fun _ hx eq => hcd (hx c d hc hd eq))
  exact he.mono fun _ hx _ _ eq => (hx eq).elim

set_option maxHeartbeats 2300000 in
-- The zero face uses exactly the physical marking of the protected cycles.
theorem no_ties_ae (g n : ℕ) (hg : 2 ≤ g) :
    ∀ᵐ X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0)
      ∂jointGeometry.wpMeasure g (0+n) (Fin.append (fun _ => 0) (fun _ => 0)),
      TightGeometry.geodesics.NoSimpleLengthTies (X := X) := by
  let A := Fin.append (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin n => 0)
  have hA (i) : A i = 0 := by
    cases i using Fin.addCases with
    | left i => exact Fin.elim0 i
    | right i => exact Fin.append_right (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin n => 0) i
  have hst : Stable g (0+n) := by unfold Stable; omega
  let P := actualWPPeripheral g (0+n) hst
  have hu := original hst A (fun i => (hA i).ge)
  change ∀ᵐ X ∂actualWPModuliMeasure g (0+n) A, _
  filter_upwards [hu] with X hx
  intro γ δ hγ hδ _ _ he
  obtain ⟨c, hc⟩ : TightWords.Simple P γ.val := hγ
  obtain ⟨d, hd⟩ : TightWords.Simple P δ.val := hδ
  let q := marking g (0+n) A X
  have ec : cycleLength q c = TightGeometry.geodesics.length γ :=
    (TightWords.cycle_length q c).trans (congrArg (TightWords.length q) hc)
  have ed : cycleLength q d = TightGeometry.geodesics.length δ :=
    (TightWords.cycle_length q d).trans (congrArg (TightWords.length q) hd)
  have hi : ¬ ∃ i, boundary P i = c := by
    rintro ⟨i, rfl⟩
    exact γ.property.ne' (ec.symm.trans ((boundary_length q i).trans (hA i)))
  have hj : ¬ ∃ i, boundary P i = d := by
    rintro ⟨i, rfl⟩
    exact δ.property.ne' (ed.symm.trans ((boundary_length q i).trans (hA i)))
  have eq := hx c d hi hj (ec.trans (he.trans ed.symm))
  exact Subtype.ext (hc.symm.trans ((congrArg Subtype.val eq).trans hd))

end WP.V5.GenuineChildCut.TightNoTies
end
