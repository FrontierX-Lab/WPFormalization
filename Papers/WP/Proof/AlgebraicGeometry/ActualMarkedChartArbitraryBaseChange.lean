import Papers.WP.Proof.AlgebraicGeometry.ActualStableGenusOneOpenCharts

/-! The universal comparison of actual marked curves commutes with arbitrary base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {T S W V : Scheme.{0}} {g n : ℕ} (q : T ⟶ ground) (p : S ⟶ ground)
    (G : StableMarkedCurveFamily T g n) (F : StableMarkedCurveFamily S g n)

namespace MarkedChartSpan

variable {q p G F} (C : MarkedChartSpan q p G F W)


/-- Reindex the common curve of a comparison over a new test scheme. -/
def reindex {X : Scheme.{0}} (z : X ⟶ W) : MarkedChartSpan q p G F X where
  curve := pullback C.projection z
  projection := pullback.snd C.projection z
  left := z ≫ C.left
  right := z ≫ C.right
  comm := by rw [Category.assoc, C.comm, Category.assoc]
  toLeft := pullback.fst C.projection z ≫ C.toLeft
  toRight := pullback.fst C.projection z ≫ C.toRight
  leftCart := (IsPullback.of_hasPullback _ _).paste_horiz C.leftCart
  rightCart := (IsPullback.of_hasPullback _ _).paste_horiz C.rightCart
  marks := cartesianMarks _ _ _ C.section_eq
  section_eq := cartesianMarks_snd _ _ _ C.section_eq
  leftMarks i := by
    rw [← Category.assoc, cartesianMarks_fst, Category.assoc, C.leftMarks, Category.assoc]
  rightMarks i := by
    rw [← Category.assoc, cartesianMarks_fst, Category.assoc, C.rightMarks, Category.assoc]

variable {U : Scheme.{0}} (t : V ⟶ S)
    (D : MarkedChartSpan q (t ≫ p) G (cartesianStableFamily F t) U)

private theorem compose_factors {X : Scheme.{0}}
    (B : MarkedChartSpan q (t ≫ p) G (cartesianStableFamily F t) X)
    (k : X ⟶ U) (h : B.Factors D k) :
    (composeRight t B).Factors (composeRight t D) k := by
  obtain ⟨hl, hr, z, hz, hl', hr'⟩ := h
  refine ⟨hl, ?_, z, hz, hl', ?_⟩
  · exact (Category.assoc _ _ _).symm.trans (congrArg (fun u => u ≫ t) hr)
  · exact (Category.assoc _ _ _).symm.trans (congrArg (fun u =>
      u ≫ pullback.fst F.prestable.projection t) hr')

private theorem factors_of_agree {X : Scheme.{0}} (f : U ⟶ W)
    (h : (composeRight t D).Factors C f) (z : X ⟶ W) (k : X ⟶ V)
    (e : k ≫ t = z ≫ C.right) (l : X ⟶ U) (hl : l ≫ f = z) (hr : l ≫ D.right = k) :
    ((C.reindex z).liftRight t k e).Factors D l := by
  obtain ⟨h₁, _, d, hd, hd₁, hd₂⟩ := h
  change f ≫ C.left = D.left at h₁
  change d ≫ C.projection = D.projection ≫ f at hd
  change d ≫ C.toLeft = D.toLeft at hd₁
  change d ≫ C.toRight = D.toRight ≫ pullback.fst F.prestable.projection t at hd₂
  have hd' : IsPullback d D.projection C.projection f := by
    apply IsPullback.of_right _ hd C.leftCart
    rw [hd₁, h₁]
    exact D.leftCart
  let u := pullback.fst C.projection z
  let v := pullback.snd C.projection z
  have hw : u ≫ C.projection = (v ≫ l) ≫ f := by
    rw [Category.assoc, hl]
    exact pullback.condition
  let w := hd'.lift u (v ≫ l) hw
  have hw₁ : w ≫ d = u := hd'.lift_fst _ _ _
  have hw₂ : w ≫ D.projection = v ≫ l := hd'.lift_snd _ _ _
  refine ⟨?_, hr, w, hw₂, ?_, ?_⟩
  · change l ≫ D.left = z ≫ C.left
    rw [← h₁, ← Category.assoc, hl]
  · rw [← hd₁, ← Category.assoc, hw₁]
    rfl
  apply pullback.hom_ext
  · rw [Category.assoc, ← hd₂, ← Category.assoc, hw₁, liftRight_fst]
    rfl
  · rw [Category.assoc, show D.toRight ≫ pullback.snd F.prestable.projection t =
      D.projection ≫ D.right from D.rightCart.w, ← Category.assoc, hw₂, Category.assoc, hr,
      liftRight_snd]
    rfl

/-- Universal comparisons on the original and the changed base give an actual
Cartesian square over the right target. -/
theorem universal_pullback_right (hc : C.Universal) (hd : D.Universal) :
    ∃ f : U ⟶ W, IsPullback f D.right C.right t := by
  obtain ⟨f, hf, _⟩ := hc (composeRight t D)
  refine ⟨f, IsPullback.mk' hf.2.1 ?_ ?_⟩
  · intro X l l' hz hk
    have e : (l ≫ D.right) ≫ t = (l ≫ f) ≫ C.right := by
      rw [Category.assoc, Category.assoc, hf.2.1]
      rfl
    exact (hd _).unique (C.factors_of_agree t D f hf _ _ e l rfl rfl)
      (C.factors_of_agree t D f hf _ _ e l' hz.symm hk.symm)
  intro X z k e
  let B := (C.reindex z).liftRight t k e.symm
  obtain ⟨l, hl, _⟩ := hd B
  refine ⟨l, (hc (composeRight t B)).unique
    ((compose_factors t D B l hl).trans hf) ?_, hl.2.1⟩
  exact ⟨rfl, e, pullback.fst C.projection z, pullback.condition, rfl,
    ((C.reindex z).liftRight_fst t k e.symm).symm⟩

/-- The same base change statement for the left target. -/
theorem universal_pullback_left (s : V ⟶ T)
    (B : MarkedChartSpan (s ≫ q) p (cartesianStableFamily G s) F U)
    (hc : C.Universal) (hb : B.Universal) :
    ∃ f : U ⟶ W, IsPullback f B.left C.left s :=
  C.flip.universal_pullback_right s B.flip (C.universal_flip hc) (B.universal_flip hb)

end MarkedChartSpan
end WP.AlgebraicGeometry.MarkedCurves
