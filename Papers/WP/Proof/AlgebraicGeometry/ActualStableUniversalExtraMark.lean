import Papers.WP.Proof.AlgebraicGeometry.ActualStableUniversalChartRestriction

/-! Adjoining a mark to the actual universal comparison. -/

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

namespace MarkedChartSpan
open FreshMark

variable {q p}
    (hG : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))
    (C : MarkedChartSpan q p (actualStableSelectedMarks Fin.castSuccEmb G hG) F W)

local notation "H" => actualStableSelectedMarks Fin.castSuccEmb G hG
local notation "a" => G.prestable.marks (Fin.last n)
local notation "u" => base F
local notation "v" => pullback.fst F.prestable.projection u
local notation "w" => pullback.snd F.prestable.projection u

/-- The extra section transported from the original test curve by the left square. -/
def extra : W ⟶ C.curve :=
  C.leftCart.lift (C.left ≫ a) (𝟙 W) (by
    change (C.left ≫ a) ≫ G.prestable.projection = _
    rw [Category.assoc, G.prestable.section_eq, Category.comp_id, Category.id_comp])

theorem extra_left : extra G F hG C ≫ C.toLeft = C.left ≫ a := C.leftCart.lift_fst _ _ _
theorem extra_section : extra G F hG C ≫ C.projection = 𝟙 _ := C.leftCart.lift_snd _ _ _

local notation "z" => extra G F hG C

private theorem old_mark_range (i : Fin n) :
    Set.range (C.marks i) = C.toRight ⁻¹' Set.range (F.prestable.marks i) := by
  have e : IsPullback (C.marks i ≫ C.projection) C.right C.right
      (F.prestable.marks i ≫ F.prestable.projection) := by
    rw [C.section_eq, F.prestable.section_eq]
    exact IsPullback.id_horiz C.right
  have k := e.of_right (C.rightMarks i) C.rightCart.flip
  simpa only [Set.preimage_univ, Set.image_univ] using
    Scheme.image_preimage_eq_of_isPullback k.flip (Set.univ : Set S)

private theorem extra_range : Set.range (z ≫ C.toRight) ⊆ Set.range (point F) := by
  rintro _ ⟨x, rfl⟩
  apply (mem_point_range F _).mpr
  intro i hi
  have hx : z x ∈ Set.range (C.marks i) := by
    rw [old_mark_range G F hG C i]
    exact hi
  obtain ⟨y, hy⟩ := hx
  have h₁ : C.toLeft (z x) = a (C.left x) :=
    congrArg (fun f : W ⟶ G.prestable.curve => f x) (extra_left G F hG C)
  have h₂ : C.toLeft (C.marks i y) = G.prestable.marks i.castSucc (C.left y) :=
    congrArg (fun f : W ⟶ G.prestable.curve => f y) (C.leftMarks i)
  exact (Set.disjoint_left.mp (G.prestable.disjoint (Fin.castSucc_ne_last i)))
    (Set.mem_range_self (C.left y)) ⟨C.left x, h₁.symm.trans
      ((congrArg C.toLeft hy.symm).trans h₂)⟩

/-- The image of the additional section in the complement of all old sections. -/
def newParameter : W ⟶ parameter F :=
  IsOpenImmersion.lift (point F) (z ≫ C.toRight) (extra_range G F hG C)

local notation "k" => newParameter G F hG C

theorem newParameter_point : k ≫ point F = z ≫ C.toRight :=
  IsOpenImmersion.lift_fac _ _ _

theorem newParameter_base : k ≫ u = C.right := by
  rw [base, ← Category.assoc, newParameter_point, Category.assoc, C.rightCart.w,
    ← Category.assoc, extra_section, Category.id_comp]

variable [SmoothOfRelativeDimension 1 F.prestable.projection]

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

end MarkedChartSpan
end WP.AlgebraicGeometry.MarkedCurves
