import Papers.WP.Proof.AlgebraicGeometry.ActualStableChartUniversalSpan
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyOverPullback

/-! Representable comparison of the actual marked families gives products
in the category of locally Noetherian families when the base of the
comparison is locally Noetherian. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g n : ℕ} {A B C : M g n}

/-- Product property for two Cartesian arrows in the total category of families. -/
def isChartProduct (a : C ⟶ A) (b : C ⟶ B) : Prop :=
  ∀ {D : M g n} (f : D ⟶ A) (k : D ⟶ B), ∃! m : D ⟶ C, m ≫ a = f ∧ m ≫ b = k

private def commonSpan (a : C ⟶ A) (b : C ⟶ B) :
    MarkedChartSpan A.ground B.ground A.family B.family C.base where
  curve := C.family.prestable.curve
  projection := C.family.prestable.projection
  left := a.baseMap
  right := b.baseMap
  comm := a.ground_eq.trans b.ground_eq.symm
  toLeft := a.totalMap
  toRight := b.totalMap
  leftCart := a.square
  rightCart := b.square
  marks := C.family.prestable.marks
  section_eq := C.family.prestable.section_eq
  leftMarks := a.marks
  rightMarks := b.marks

private theorem isChartProduct_of_universal (a : C ⟶ A) (b : C ⟶ B)
    (h : (commonSpan a b).Universal) : isChartProduct a b := by
  intro D f k
  obtain ⟨u, ⟨hu, hv, z, hz, hf, hk⟩, he⟩ := h (commonSpan f k)
  obtain ⟨m, ⟨hm, ha⟩, hm'⟩ := lift_unique f a u hu
  have ht : m.totalMap = z := by
    apply a.square.hom_ext
    · exact (congrArg Arrow.totalMap ha).trans hf.symm
    · exact m.square.w.trans ((congrArg (D.family.prestable.projection ≫ ·) hm).trans hz.symm)
  refine ⟨m, ⟨ha, Arrow.ext ((congrArg (· ≫ b.baseMap) hm).trans hv)
    ((congrArg (· ≫ b.totalMap) ht).trans hk)⟩, ?_⟩
  rintro s ⟨hs, hs'⟩
  exact hm' s ⟨he s.baseMap ⟨congrArg Arrow.baseMap hs, congrArg Arrow.baseMap hs',
    s.totalMap, s.square.w, congrArg Arrow.totalMap hs, congrArg Arrow.totalMap hs'⟩, hs⟩

variable (A B) {W : Scheme.{0}} [IsLocallyNoetherian W]
    (L : MarkedChartSpan A.ground B.ground A.family B.family W)

private def fromSpan : A.pull L.left ⟶ B where
  baseMap := L.right
  totalMap := L.leftCart.isoPullback.inv ≫ L.toRight
  ground_eq := L.comm.symm
  square := by
    have hi : IsPullback L.leftCart.isoPullback.inv (pullback.snd _ _) L.projection (𝟙 W) :=
      IsPullback.of_horiz_isIso ⟨L.leftCart.isoPullback_inv_snd.trans (Category.comp_id _).symm⟩
    have he := hi.paste_horiz L.rightCart
    rw [Category.id_comp] at he
    exact he
  marks j := by
    have hm : (A.pull L.left).family.prestable.marks j ≫ L.leftCart.isoPullback.inv =
        L.marks j := by
      apply L.leftCart.hom_ext
      · rw [Category.assoc, L.leftCart.isoPullback_inv_fst, L.leftMarks]
        exact (A.pullMap L.left).marks j
      · rw [Category.assoc, L.leftCart.isoPullback_inv_snd, L.section_eq]
        exact (A.pull L.left).family.prestable.section_eq j
    rw [← Category.assoc, hm, L.rightMarks]

/-- A universal span identifies a chart product on the same parameter scheme
and with the same projections. -/
theorem chartProduct_of_span (h : L.Universal) :
    ∃ b : A.pull L.left ⟶ B, b.baseMap = L.right ∧ isChartProduct (A.pullMap L.left) b := by
  let a := A.pullMap L.left
  let b := fromSpan A B L
  let P := commonSpan a b
  have e : P.Factors L (𝟙 W) :=
    ⟨Category.id_comp _, Category.id_comp _, L.leftCart.isoPullback.inv,
      L.leftCart.isoPullback_inv_snd.trans (Category.comp_id _).symm,
      L.leftCart.isoPullback_inv_fst, rfl⟩
  have r : L.Factors P (𝟙 W) :=
    ⟨Category.id_comp _, Category.id_comp _, L.leftCart.isoPullback.hom,
      L.leftCart.isoPullback_hom_snd.trans (Category.comp_id _).symm,
      L.leftCart.isoPullback_hom_fst, L.leftCart.isoPullback.hom_inv_id_assoc _⟩
  refine ⟨b, rfl, isChartProduct_of_universal a b ?_⟩
  intro V D
  obtain ⟨k, hk, hu⟩ := h D
  refine ⟨k, ?_, ?_⟩
  · simpa only [Category.comp_id] using hk.trans r
  · intro t ht
    exact (Category.comp_id t).symm.trans (hu _ (ht.trans e))

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
