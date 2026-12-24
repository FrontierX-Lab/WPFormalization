import Papers.WP.Proof.AlgebraicGeometry.StableMarkedZariskiDescentTransitions

/-! The inherited Cartesian gluing transitions satisfy the actual triple
scheme cocycle by the original Mathlib descent-object law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S V : Scheme.{0}} {g n : ℕ} (C : S.OpenCover)
  (D : (stableMarkedFamilyPseudofunctor g n).DescentData C.f)

private abbrev p (i : C.I₀) := (zariskiDescentFamily C D i).prestable.projection
local notation "T" => zariskiDescentTransitions C D
local notation "l" => chartOverlapFst C (p C D)
local notation "r" => chartOverlapSnd C (p C D)

private abbrev tripleOverlap (i j k : C.I₀) :=
  pullback (l i j) (l i k)

private abbrev tripleSchemePoint {i j k : C.I₀} (w : V ⟶ tripleOverlap C D i j k) :=
  w ≫ pullback.fst (l i j) (l i k) ≫ l i j

private abbrev tripleSecondPoint {i j k : C.I₀} (w : V ⟶ tripleOverlap C D i j k) :=
  w ≫ pullback.fst (l i j) (l i k) ≫ r i j

private abbrev tripleThirdPoint {i j k : C.I₀} (w : V ⟶ tripleOverlap C D i j k) :=
  w ≫ pullback.snd (l i j) (l i k) ≫ r i k

private theorem triple_first_total (i j k : C.I₀) :
    (T).triple i j k ≫ pullback.fst (l j k) (l j i) ≫ l j k =
      pullback.fst (l i j) (l i k) ≫ (T).map i j ≫ l j i := by
  rw [← Category.assoc, Category.assoc, pullback.condition (f := l j k) (g := l j i),
    ← Category.assoc, CartesianOverlapTransitions.triple_snd, Category.assoc]

private theorem triple_first_base (i j k : C.I₀) :
    (T).triple i j k ≫ pullback.fst (l j k) (l j i) ≫ r j k =
      pullback.snd (l i j) (l i k) ≫ r i k := by
  change ((_ ≫ _) : tripleOverlap C D i j k ⟶ C.X k) = _
  rw [← Category.assoc, CartesianOverlapTransitions.triple, pullback.lift_fst, pullback.lift_snd]

private theorem triple_step {i j k : C.I₀} (w : V ⟶ tripleOverlap C D i j k)
    (q : V ⟶ S) (a : V ⟶ C.X i) (b : V ⟶ C.X j) (c : V ⟶ C.X k)
    (ha : a ≫ C.f i = q) (hb : b ≫ C.f j = q)
    (x : V ⟶ (zariskiDescentFamily C D i).prestable.curve) (hx : x ≫ p C D i = a)
    (h₁ : tripleSchemePoint C D w = x)
    (h₂ : tripleSecondPoint C D w = b) (h₃ : tripleThirdPoint C D w = c) :
    tripleSchemePoint C D (w ≫ (T).triple i j k) =
        stableMarkedDescentPoint D q a b ha hb x hx ∧
      tripleSecondPoint C D (w ≫ (T).triple i j k) = c ∧
      tripleThirdPoint C D (w ≫ (T).triple i j k) = a := by
  refine ⟨?_, ?_, ?_⟩
  · change (w ≫ (T).triple i j k) ≫ pullback.fst (l j k) (l j i) ≫ l j k = _
    rw [Category.assoc, triple_first_total, ← Category.assoc w, zariskiDescentTransitions_fst_on]
    apply stableMarkedDescentPoint_congr D
    · calc
        _ = (tripleSchemePoint C D w ≫ p C D i) ≫ C.f i := by
          simp only [tripleSchemePoint, Category.assoc]
        _ = q := by rw [h₁, hx, ha]
    · rw [show (w ≫ pullback.fst (l i j) (l i k)) ≫ (l i j ≫ p C D i) =
        tripleSchemePoint C D w ≫ p C D i by simp only [tripleSchemePoint, Category.assoc], h₁, hx]
    · simpa only [tripleSecondPoint, Category.assoc] using h₂
    · simpa only [tripleSchemePoint, Category.assoc] using h₁
  · change (w ≫ (T).triple i j k) ≫ pullback.fst (l j k) (l j i) ≫ r j k = c
    rwa [Category.assoc, triple_first_base]
  · change (w ≫ (T).triple i j k) ≫ pullback.snd (l j k) (l j i) ≫ r j i = a
    rw [Category.assoc, CartesianOverlapTransitions.triple_snd_assoc, (T).left]
    simpa only [tripleSchemePoint, Category.assoc, hx] using congrArg (fun d => d ≫ p C D i) h₁

set_option maxHeartbeats 900000 in
/-- The triple overlap of the actual stable marked families has the
specified gluing cocycle. -/
theorem zariskiDescentTransitions_cocycle (i j k : C.I₀) :
    (T).triple i j k ≫ (T).triple j k i ≫ (T).triple k i j = 𝟙 _ := by
  let V := tripleOverlap C D i j k
  let w : V ⟶ V := 𝟙 V
  let x := tripleSchemePoint C D w
  let a := x ≫ p C D i
  let b := tripleSecondPoint C D w
  let c := tripleThirdPoint C D w
  let q := a ≫ C.f i
  have hb : b ≫ C.f j = q := by
    change (w ≫ pullback.fst (l i j) (l i k) ≫ r i j) ≫ C.f j =
      ((w ≫ pullback.fst (l i j) (l i k) ≫ l i j) ≫ p C D i) ≫ C.f i
    simp only [Category.assoc]
    rw [pullback.condition (f := p C D i ≫ C.f i) (g := C.f j)]
  have hc : c ≫ C.f k = q := by
    calc
      _ = w ≫ (pullback.snd (l i j) (l i k) ≫ l i k) ≫ (p C D i ≫ C.f i) := by
        simp only [c, tripleThirdPoint, Category.assoc,
          pullback.condition (f := p C D i ≫ C.f i) (g := C.f k)]
      _ = w ≫ (pullback.fst (l i j) (l i k) ≫ l i j) ≫ (p C D i ≫ C.f i) := by
        rw [pullback.condition (f := l i j) (g := l i k)]
      _ = q := by simp only [q, a, x, tripleSchemePoint, Category.assoc]
  let y := stableMarkedDescentPoint D q a b rfl hb x rfl
  have hy : y ≫ p C D j = b := stableMarkedDescentPoint_over D q a b rfl hb x rfl
  let z := stableMarkedDescentPoint D q b c hb hc y hy
  have hz : z ≫ p C D k = c := stableMarkedDescentPoint_over D q b c hb hc y hy
  obtain ⟨h₁, h₂, h₃⟩ := triple_step C D w q a b c rfl hb x rfl rfl rfl rfl
  obtain ⟨h₄, h₅, h₆⟩ := triple_step C D (w ≫ (T).triple i j k)
    q b c a hb hc y hy h₁ h₂ h₃
  obtain ⟨h₇, _, _⟩ := triple_step C D ((w ≫ (T).triple i j k) ≫ (T).triple j k i)
    q c a b hc rfl z hz h₄ h₅ h₆
  have h₈ : stableMarkedDescentPoint D q c a hc rfl z hz = x := by
    dsimp only [z, y]
    rw [stableMarkedDescentPoint_trans, stableMarkedDescentPoint_trans, stableMarkedDescentPoint_self]
  have hh := h₇.trans h₈
  apply (cancel_mono (pullback.fst (l i j) (l i k) ≫ l i j)).mp
  simpa only [tripleSchemePoint, w, x, Category.assoc, Category.id_comp] using hh

end WP.AlgebraicGeometry.MarkedCurves
