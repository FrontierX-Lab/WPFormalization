import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceAction

/-! The action of the universal self-comparison on any marked comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

local notation "K" => Spec (CommRingCat.of ℂ)

variable {T S R V W U A : Scheme.{0}} {g n : ℕ} {q : T ⟶ K} {p : S ⟶ K} {r : R ⟶ K}
    {G : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}
    {H : StableMarkedCurveFamily R g n}

variable (C : MarkedChartSpan q p G F W) (P : MarkedChartSpan p p F F U)

abbrev identitySpan (p : S ⟶ K) (F : StableMarkedCurveFamily S g n) :
    MarkedChartSpan p p F F S where
  curve := F.prestable.curve
  projection := F.prestable.projection
  marks := F.prestable.marks
  section_eq := F.prestable.section_eq
  left := 𝟙 _
  right := 𝟙 _
  comm := rfl
  toLeft := 𝟙 _
  toRight := 𝟙 _
  leftCart := IsPullback.of_horiz_isIso ⟨by simp⟩
  rightCart := IsPullback.of_horiz_isIso ⟨by simp⟩
  leftMarks _ := by simp
  rightMarks _ := by simp

/-- The adjusting arrow between two points of a comparison over the same test. -/
def Moves (t : V ⟶ W) (u : V ⟶ U) (v : V ⟶ W) : Prop :=
  ∃ h : u ≫ P.left = t ≫ C.right, (act (C.reindex t) P u h).Factors C v

variable {C P} {t v v' : V ⟶ W} {u u' : V ⟶ U}

theorem Moves.left (h : Moves C P t u v) : v ≫ C.left = t ≫ C.left := h.choose_spec.1

theorem Moves.right (h : Moves C P t u v) : v ≫ C.right = u ≫ P.right := h.choose_spec.2.1

theorem Moves.source (h : Moves C P t u v) : u ≫ P.left = t ≫ C.right := h.choose

theorem Moves.restrict (h : Moves C P t u v) (i : A ⟶ V) :
    Moves C P (i ≫ t) (i ≫ u) (i ≫ v) := by
  obtain ⟨hu, hv⟩ := h
  have h₁ : (C.reindex (i ≫ t)).Factors (C.reindex t) i :=
    C.factors_reindex (C.reindex_factors _)
  exact ⟨by rw [Category.assoc, hu, Category.assoc],
    (act_restrict (C.reindex t) P u hu h₁).trans hv⟩

theorem Moves.unique_output (hc : C.Universal) (h : Moves C P t u v) (h' : Moves C P t u v') :
    v = v' := (hc _).unique h.choose_spec h'.choose_spec

theorem Moves.unique_arrow (hp : P.Universal) (h : Moves C P t u v) (h' : Moves C P t u' v) :
    u = u' := (hp _).unique (act_inverse _ _ _ _ _ _ h.choose_spec)
      (act_inverse _ _ _ _ _ _ h'.choose_spec)

theorem moves_output (hc : C.Universal) (hu : u ≫ P.left = t ≫ C.right) :
    ∃ v, Moves C P t u v := by
  obtain ⟨v, hv, _⟩ := hc (act (C.reindex t) P u hu)
  exact ⟨v, hu, hv⟩

theorem moves_arrow (hp : P.Universal) (hv : v ≫ C.left = t ≫ C.left) :
    ∃ u, Moves C P t u v := by
  obtain ⟨u, hu, _⟩ := hp (act (C.reindex t).flip C v hv)
  exact ⟨u, hu.1, act_inverse _ _ _ _ _ _ hu⟩

theorem moves_identity (C : MarkedChartSpan q p G F W) {e : S ⟶ U}
    (he : (identitySpan p F).Factors P e) (t : V ⟶ W) :
    Moves C P t ((t ≫ C.right) ≫ e) t := by
  obtain ⟨hl, hr, z, hz, hz₁, hz₂⟩ := he
  let B := C.reindex t
  change e ≫ P.left = 𝟙 _ at hl
  change e ≫ P.right = 𝟙 _ at hr
  change z ≫ P.toLeft = 𝟙 _ at hz₁
  change z ≫ P.toRight = 𝟙 _ at hz₂
  change z ≫ P.projection = F.prestable.projection ≫ e at hz
  have h : (B.right ≫ e) ≫ P.left = B.right := by rw [Category.assoc, hl, Category.comp_id]
  have H : link B P (B.right ≫ e) h = B.toRight ≫ z := by
    apply P.leftCart.hom_ext
    · rw [link_left, Category.assoc, hz₁, Category.comp_id]
    rw [link_proj, Category.assoc, hz, ← Category.assoc B.toRight, B.rightCart.w, Category.assoc]
  refine ⟨h, rfl, ?_, pullback.fst _ _, pullback.condition, rfl, ?_⟩
  · change B.right = (B.right ≫ e) ≫ P.right
    rw [Category.assoc, hr, Category.comp_id]
  change B.toRight = link B P (B.right ≫ e) h ≫ P.toRight
  rw [H, Category.assoc, hz₂, Category.comp_id]

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
