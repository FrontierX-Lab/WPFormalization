import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedChartSpan

/-! The scheme representing the actual marked comparison is a universal Cartesian span. -/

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

local notation "l" => pullback.fst q p
local notation "r" => pullback.snd q p
local notation "A" => cartesianStableFamily G l
local notation "B" => cartesianStableFamily F r
local notation "a" => pullback.snd G.prestable.projection l
local notation "b" => pullback.snd F.prestable.projection r
local notation "H" => actualStableChartComparison q p G F
local notation "M" => C.overPair

open MarkedParameter

private theorem comparison_exists : ∃ x : (H).obj.obj (op M),
    C.productLeft_cart.isoPullback.hom ≫ total A B (T := M) x ≫
      pullback.fst b (M).hom = C.toProductRight := by
  let u := C.productLeft_cart.isoPullback
  let v := C.productRight_cart.isoPullback
  have hl (i : Fin n) : C.marks i ≫ u.hom =
      (cartesianStableFamily A (M).hom).prestable.marks i := by
    apply pullback.hom_ext
    · rw [Category.assoc, show u.hom ≫ pullback.fst a (M).hom = C.toProductLeft
        from C.productLeft_cart.isoPullback_hom_fst, C.productLeft_marks]
      exact (cartesianMarks_fst _ _ _ (A).prestable.section_eq i).symm
    · rw [Category.assoc, show u.hom ≫ pullback.snd a (M).hom = C.projection
        from C.productLeft_cart.isoPullback_hom_snd, C.section_eq]
      exact (cartesianMarks_snd _ _ _ (A).prestable.section_eq i).symm
  have hr (i : Fin n) : C.marks i ≫ v.hom =
      (cartesianStableFamily B (M).hom).prestable.marks i := by
    apply pullback.hom_ext
    · rw [Category.assoc, show v.hom ≫ pullback.fst b (M).hom = C.toProductRight
        from C.productRight_cart.isoPullback_hom_fst, C.productRight_marks]
      exact (cartesianMarks_fst _ _ _ (B).prestable.section_eq i).symm
    · rw [Category.assoc, show v.hom ≫ pullback.snd b (M).hom = C.projection
        from C.productRight_cart.isoPullback_hom_snd, C.section_eq]
      exact (cartesianMarks_snd _ _ _ (B).prestable.section_eq i).symm
  let z : cartesianStableFamily A (M).hom ⟶ cartesianStableFamily B (M).hom :=
    ⟨u.symm.trans v, by
      apply (cancel_epi u.hom).mp
      change u.hom ≫ (u.inv ≫ v.hom) ≫ pullback.snd b (M).hom =
        u.hom ≫ pullback.snd a (M).hom
      rw [Category.assoc, u.hom_inv_id_assoc]
      exact C.productRight_cart.isoPullback_hom_snd.trans
        C.productLeft_cart.isoPullback_hom_snd.symm, fun i => by
      rw [← hl, ← hr]
      change (C.marks i ≫ u.hom) ≫ u.inv ≫ v.hom = _
      rw [Category.assoc, u.hom_inv_id_assoc]⟩
  refine ⟨z, ?_⟩
  change u.hom ≫ (u.inv ≫ v.hom) ≫ pullback.fst b (M).hom = _
  rw [Category.assoc, u.hom_inv_id_assoc]
  exact C.productRight_cart.isoPullback_hom_fst

variable {Y : Over (pullback q p)}

/-- Compose the maps of the actual universal comparison with the product projections. -/
def spanOfPoint (w : cartesianStableFamily A Y.hom ⟶ cartesianStableFamily B Y.hom) :
    MarkedChartSpan q p G F Y.left where
  curve := pullback a Y.hom
  projection := pullback.snd a Y.hom
  left := Y.hom ≫ l
  right := Y.hom ≫ r
  comm := by rw [Category.assoc, pullback.condition, Category.assoc]
  toLeft := pullback.fst a Y.hom ≫ pullback.fst G.prestable.projection l
  toRight := (w.iso.hom ≫ pullback.fst b Y.hom) ≫ pullback.fst F.prestable.projection r
  leftCart := (IsPullback.of_hasPullback a Y.hom).paste_horiz
    (IsPullback.of_hasPullback G.prestable.projection l)
  rightCart := (FreshMark.ofMarkedIso (F := B) («b» := Y.hom) w).1.paste_horiz
    (IsPullback.of_hasPullback F.prestable.projection r)
  marks := (cartesianStableFamily A Y.hom).prestable.marks
  section_eq := (cartesianStableFamily A Y.hom).prestable.section_eq
  leftMarks i := by
    rw [← Category.assoc, show (cartesianStableFamily A Y.hom).prestable.marks i ≫
      pullback.fst a Y.hom = Y.hom ≫ (A).prestable.marks i from
        cartesianMarks_fst _ _ _ (A).prestable.section_eq i, Category.assoc, Category.assoc]
    exact congrArg (fun z => Y.hom ≫ z) (cartesianMarks_fst _ _ _ G.prestable.section_eq i)
  rightMarks i := by
    have hm : (cartesianStableFamily A Y.hom).prestable.marks i ≫
        w.iso.hom ≫ pullback.fst b Y.hom = Y.hom ≫ (B).prestable.marks i :=
      (FreshMark.ofMarkedIso (F := B) («b» := Y.hom) w).2 i
    rw [← Category.assoc, hm, Category.assoc, Category.assoc]
    exact congrArg (fun z => Y.hom ≫ z) (cartesianMarks_fst _ _ _ F.prestable.section_eq i)

variable (E : (actualStableChartComparison q p G F).obj.RepresentableBy Y)

private theorem projection_formula (i : M ⟶ Y) :
    total A B (T := M) (E.homEquiv i) ≫ pullback.fst b (M).hom =
      restriction a i ≫ total A B (T := Y) (E.homEquiv (𝟙 Y)) ≫ pullback.fst b Y.hom := by
  have ht : (H).obj.map i.op (E.homEquiv (𝟙 Y)) = E.homEquiv i := by
    rw [← E.homEquiv_comp, Category.comp_id]
  rw [← ht]
  exact stableMarkedPullHomRestriction_fst A B Y.hom Y.hom (E.homEquiv (𝟙 Y))
    i.left (M).hom (M).hom (Over.w i) (Over.w i)

/-- The displayed universal comparison and its two original projections. -/
def represented (e : (H).obj.RepresentableBy Y) : MarkedChartSpan q p G F Y.left :=
  spanOfPoint (G := G) (F := F) (Y := Y) (e.homEquiv (𝟙 Y))

private theorem compare (e : (H).obj.RepresentableBy Y) (i : M ⟶ Y) :
    C.Factors (represented e) i.left ↔
      C.productLeft_cart.isoPullback.hom ≫ total A B (T := M) (e.homEquiv i) ≫
        pullback.fst b (M).hom = C.toProductRight := by
  let z := C.productLeft_cart.isoPullback.hom ≫ restriction a i
  let y := total A B (T := Y) (e.homEquiv (𝟙 Y))
  have hz : z ≫ pullback.snd a Y.hom = C.projection ≫ i.left := by
    rw [show z = _ ≫ _ from rfl, Category.assoc, restriction_snd,
      ← Category.assoc, C.productLeft_cart.isoPullback_hom_snd]
  have hzl : z ≫ pullback.fst a Y.hom = C.toProductLeft := by
    rw [show z = _ ≫ _ from rfl, Category.assoc, restriction_fst]
    exact C.productLeft_cart.isoPullback_hom_fst
  have hleft : z ≫ (represented e).toLeft = C.toLeft := by
    change z ≫ pullback.fst a Y.hom ≫ pullback.fst G.prestable.projection l = _
    rw [← Category.assoc, hzl, C.productLeft_fst]
  have hl : i.left ≫ (represented e).left = C.left := by
    change i.left ≫ Y.hom ≫ l = _
    rw [← Category.assoc, Over.w, C.over_left]
  have hr : i.left ≫ (represented e).right = C.right := by
    change i.left ≫ Y.hom ≫ r = _
    rw [← Category.assoc, Over.w, C.over_right]
  rw [projection_formula C e i, ← Category.assoc]
  change _ ↔ z ≫ y ≫ pullback.fst b Y.hom = C.toProductRight
  constructor
  · rintro ⟨_, _, w, hw, hw₁, hw₂⟩
    have hwz : w = z := (represented e).leftCart.hom_ext (hw₁.trans hleft.symm)
      (hw.trans hz.symm)
    rw [hwz] at hw₂
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, C.productRight_fst]
      change z ≫ (y ≫ pullback.fst b Y.hom) ≫ pullback.fst F.prestable.projection r = _
      exact hw₂
    · have hy : y ≫ pullback.snd b Y.hom = pullback.snd a Y.hom :=
        (show cartesianStableFamily A Y.hom ⟶ cartesianStableFamily B Y.hom from
          e.homEquiv (𝟙 Y)).hom_over
      rw [Category.assoc z, Category.assoc y, pullback.condition, ← Category.assoc y, hy,
        ← Category.assoc z, hz, Category.assoc C.projection, Over.w, C.productRight_snd]
  · intro h
    refine ⟨hl, hr, z, hz, hleft, ?_⟩
    change z ≫ (y ≫ pullback.fst b Y.hom) ≫ pullback.fst F.prestable.projection r = _
    rw [← Category.assoc, h, C.productRight_fst]

/-- The representative is universal even with respect to tests given by arbitrary
Cartesian squares, without choosing canonical pullbacks in the test. -/
theorem represented_universal (e : (H).obj.RepresentableBy Y) : (represented e).Universal := by
  intro W C
  obtain ⟨x, hx⟩ := comparison_exists C
  let i : C.overPair ⟶ Y := e.homEquiv.symm x
  have hi : e.homEquiv i = x := e.homEquiv.apply_symm_apply _
  refine ⟨i.left, (compare C e i).mpr (by rw [hi]; exact hx), ?_⟩
  intro k hk
  have hw : k ≫ Y.hom = C.overPair.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, C.over_left]
      exact hk.1
    · rw [Category.assoc, C.over_right]
      exact hk.2.1
  let j : C.overPair ⟶ Y := Over.homMk k hw
  have hj : j = i := by
    apply e.homEquiv.injective
    rw [hi]
    apply MarkedParameter.ext A B (T := C.overPair)
    apply (cancel_epi C.productLeft_cart.isoPullback.hom).mp
    exact ((compare C e j).mp hk).trans hx.symm
  exact congrArg (fun t : C.overPair ⟶ Y => t.left) hj

end MarkedChartSpan

end WP.AlgebraicGeometry.MarkedCurves
