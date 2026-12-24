import Papers.WP.Proof.AlgebraicGeometry.ActualNodalExtraMarkedFamily

/-! Universal comparison for an extra smooth mark on a family with nodes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {T S W V : Scheme.{0}} {g n : ℕ} (q : T ⟶ ground) (p : S ⟶ ground)
    (G : StableMarkedCurveFamily T g (n + 1)) (F : StableMarkedCurveFamily S g n)

namespace MarkedChartSpan.Nodal
open NodalFreshMark

variable {q p}
    (hG : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))
    (C : MarkedChartSpan q p (actualStableSelectedMarks Fin.castSuccEmb G hG) F W)

local notation "H" => actualStableSelectedMarks Fin.castSuccEmb G hG
local notation "a" => G.prestable.marks (Fin.last n)
local notation "u" => base F
local notation "v" => pullback.fst F.prestable.projection u
local notation "w" => pullback.snd F.prestable.projection u

local notation "z" => extra G F hG C

private theorem extra_range : Set.range (z ≫ C.toRight) ⊆ Set.range (point F) := by
  rw [point, Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  refine ⟨extra_mem_smoothLocus F G hG C x, ?_⟩
  have he : (z ≫ C.toRight) x ∈ Set.range (FreshMark.point F) :=
    ⟨MarkedChartSpan.newParameter G F hG C x, congrArg
      (fun f : W ⟶ F.prestable.curve => f x) (MarkedChartSpan.newParameter_point G F hG C)⟩
  rw [FreshMark.point, Scheme.Opens.range_ι] at he
  exact he

/-- The image of the additional section in the complement of all old sections. -/
def newParameter : W ⟶ parameter F :=
  IsOpenImmersion.lift (point F) (z ≫ C.toRight) (extra_range G F hG C)

local notation "k" => newParameter G F hG C

theorem newParameter_point : k ≫ point F = z ≫ C.toRight :=
  IsOpenImmersion.lift_fac _ _ _

theorem newParameter_base : k ≫ u = C.right := by
  rw [base, ← Category.assoc, newParameter_point, Category.assoc, C.rightCart.w,
    ← Category.assoc, extra_section, Category.id_comp]

/-- Simultaneously append the new mark to the common family and the chart. -/
def withExtra : MarkedChartSpan q (u ≫ p) G (family F) W := by
  let D := C.liftRight u k (newParameter_base G F hG C)
  let s : Fin (n + 1) → (W ⟶ C.curve) := Fin.snoc (α := fun _ => W ⟶ C.curve) C.marks z
  refine {
    curve := C.curve
    projection := C.projection
    left := C.left
    right := k
    comm := D.comm
    toLeft := C.toLeft
    toRight := D.toRight
    leftCart := C.leftCart
    rightCart := D.rightCart
    marks := s
    section_eq := ?_
    leftMarks := ?_
    rightMarks := ?_ }
  · intro i
    cases i using Fin.lastCases
    · rw [show s _ = z from Fin.snoc_last _ _, extra_section]
    · rename_i j
      rw [show s j.castSucc = C.marks j from Fin.snoc_castSucc _ _ _, C.section_eq]
  · intro i
    cases i using Fin.lastCases
    · rw [show s _ = z from Fin.snoc_last _ _, extra_left]
    · rename_i j
      rw [show s j.castSucc = C.marks j from Fin.snoc_castSucc _ _ _]
      exact C.leftMarks j
  intro i
  apply pullback.hom_ext
  · rw [Category.assoc, show D.toRight ≫ v = C.toRight from C.liftRight_fst _ _ _,
      Category.assoc]
    cases i using Fin.lastCases
    · rw [show s _ = z from Fin.snoc_last _ _, new_mark, newParameter_point]
    · rename_i j
      rw [show s j.castSucc = C.marks j from Fin.snoc_castSucc _ _ _, old_mark, C.rightMarks,
        ← Category.assoc, newParameter_base]
  · rw [Category.assoc, show D.toRight ≫ w = C.projection ≫ k from C.liftRight_snd _ _ _,
      ← Category.assoc, Category.assoc k, show (family F).prestable.marks i ≫ w = 𝟙 _
        from (family F).prestable.section_eq i, Category.comp_id]
    cases i using Fin.lastCases
    · rw [show s _ = z from Fin.snoc_last _ _, extra_section, Category.id_comp]
    · rename_i j
      rw [show s j.castSucc = C.marks j from Fin.snoc_castSucc _ _ _, C.section_eq,
        Category.id_comp]

/-- Forget the new mark on a comparison, returning to the two shorter families. -/
def withoutExtra (D : MarkedChartSpan q (u ≫ p) G (family F) V) :
    MarkedChartSpan q p H F V where
  curve := D.curve
  projection := D.projection
  left := D.left
  right := D.right ≫ u
  comm := D.comm.trans (Category.assoc _ _ _).symm
  toLeft := D.toLeft
  toRight := D.toRight ≫ v
  leftCart := D.leftCart
  rightCart := D.rightCart.paste_horiz (IsPullback.of_hasPullback _ _)
  marks i := D.marks i.castSucc
  section_eq i := D.section_eq i.castSucc
  leftMarks i := D.leftMarks i.castSucc
  rightMarks i := by
    rw [← Category.assoc, D.rightMarks, Category.assoc, old_mark, Category.assoc D.right u]

local notation "E" => withExtra G F hG C

private theorem parameter_eq (D : MarkedChartSpan q (u ≫ p) G (family F) V)
    (f : V ⟶ W) (hf : f ≫ C.left = D.left)
    (m : D.curve ⟶ C.curve) (hm : m ≫ C.projection = D.projection ≫ f)
    (hl : m ≫ C.toLeft = D.toLeft) (hr : m ≫ C.toRight = D.toRight ≫ v) :
    f ≫ k = D.right := by
  have he : D.marks (Fin.last n) ≫ m = f ≫ z := by
    apply C.leftCart.hom_ext
    · rw [Category.assoc, hl, D.leftMarks, Category.assoc f, extra_left,
        ← Category.assoc f, hf]
    · rw [Category.assoc, hm, ← Category.assoc, D.section_eq, Category.id_comp, Category.assoc f,
        extra_section, Category.comp_id]
  apply (cancel_mono (point F)).mp
  rw [Category.assoc, newParameter_point, ← Category.assoc, ← he, Category.assoc, hr,
    ← Category.assoc, D.rightMarks, Category.assoc D.right, new_mark]

/-- A universal comparison remains universal after adjoining a new section to the chart.
The shorter test family remains stable, and old node points are retained. -/
theorem universal_withExtra (hc : C.Universal) : (E).Universal := by
  intro V D
  let B := withoutExtra G F hG D
  obtain ⟨f, ⟨hl, _, m, hm, hm₁, hm₂⟩, hu⟩ := hc B
  have hfk : f ≫ k = D.right := parameter_eq G F hG C D f hl m hm hm₁ hm₂
  have h₁ : (E).toRight ≫ v = C.toRight := C.liftRight_fst u k
    (newParameter_base G F hG C)
  have h₂ : (E).toRight ≫ w = C.projection ≫ k := C.liftRight_snd u k
    (newParameter_base G F hG C)
  refine ⟨f, ⟨hl, hfk, m, hm, hm₁, ?_⟩, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc m, h₁]
      exact hm₂
    · rw [Category.assoc m, h₂, ← Category.assoc m, hm]
      change (D.projection ≫ f) ≫ k = _
      rw [Category.assoc D.projection, hfk]
      exact D.rightCart.w.symm
  rintro j ⟨hj, hj', x, hx, hx₁, hx₂⟩
  apply hu
  refine ⟨hj, ?_, x, hx, hx₁, ?_⟩
  · change j ≫ C.right = D.right ≫ u
    rw [← newParameter_base G F hG C, ← Category.assoc, show j ≫ k = D.right from hj']
  · change x ≫ C.toRight = D.toRight ≫ v
    rw [← h₁, ← Category.assoc, hx₂]

end MarkedChartSpan.Nodal

end WP.AlgebraicGeometry.MarkedCurves
