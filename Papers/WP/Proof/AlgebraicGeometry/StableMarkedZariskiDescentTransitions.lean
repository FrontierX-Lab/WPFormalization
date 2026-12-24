import Papers.WP.Proof.AlgebraicGeometry.StableMarkedDescentPointTransport
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedCartesianEffectiveDescent

/-! The Cartesian gluing datum extracted from an actual Zariski descent
object of stable marked curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S V : Scheme.{0}} {g n : ℕ} (C : S.OpenCover)
  (D : (stableMarkedFamilyPseudofunctor g n).DescentData C.f)

abbrev zariskiDescentFamily (i : C.I₀) : StableMarkedCurveFamily (C.X i) g n := D.obj i

private abbrev p (i : C.I₀) := (zariskiDescentFamily C D i).prestable.projection

private abbrev left (i j : C.I₀) :=
  chartOverlapFst C (p C D) i j ≫ p C D i

private abbrev right (i j : C.I₀) :=
  chartOverlapSnd C (p C D) i j

private theorem sharedBase (i j : C.I₀) :
    right C D i j ≫ C.f j = left C D i j ≫ C.f i := by
  rw [Category.assoc]
  exact pullback.condition.symm

private def zariskiDescentTransition (i j : C.I₀) :
    chartOverlap C (p C D) i j ⟶ chartOverlap C (p C D) j i :=
  pullback.lift
    (stableMarkedDescentPoint D (left C D i j ≫ C.f i) (left C D i j) (right C D i j)
      rfl (sharedBase C D i j) (chartOverlapFst C (p C D) i j) rfl)
    (left C D i j) (by
      rw [← Category.assoc, stableMarkedDescentPoint_over, sharedBase])

private theorem zariskiDescentTransition_fst (i j : C.I₀) :
    zariskiDescentTransition C D i j ≫ chartOverlapFst C (p C D) j i =
    stableMarkedDescentPoint D (left C D i j ≫ C.f i) (left C D i j) (right C D i j)
      rfl (sharedBase C D i j) (chartOverlapFst C (p C D) i j) rfl :=
  pullback.lift_fst _ _ _

/-- A Mathlib Zariski descent object gives the actual pair-overlap
identifications of the existing scheme gluing construction. -/
def zariskiDescentTransitions : CartesianOverlapTransitions C (p C D) where
  map := zariskiDescentTransition C D
  left i j := pullback.lift_snd _ _ _
  right i j := by
    rw [← Category.assoc, zariskiDescentTransition_fst, stableMarkedDescentPoint_over]
  self i := by
    have h : right C D i i = left C D i i :=
      (cancel_mono (C.f i)).mp (sharedBase C D i i)
    apply pullback.hom_ext
    · rw [zariskiDescentTransition_fst, Category.id_comp]
      change stableMarkedDescentPoint D (left C D i i ≫ C.f i) (left C D i i)
        (right C D i i) rfl (sharedBase C D i i) _ _ = _
      generalize_proofs _ hw
      revert hw
      rw [h]
      intro _
      exact stableMarkedDescentPoint_self D _ _ _ _ rfl
    · change zariskiDescentTransition C D i i ≫ right C D i i = 𝟙 _ ≫ right C D i i
      have hl : zariskiDescentTransition C D i i ≫ right C D i i = left C D i i :=
        pullback.lift_snd _ _ _
      rw [hl, Category.id_comp, h]

/-- Evaluate the chart transition on any test scheme over both base
charts. The output is the original descent datum on that same test scheme. -/
theorem zariskiDescentTransitions_fst_on (i j : C.I₀)
    (w : V ⟶ chartOverlap C (p C D) i j) :
    w ≫ (zariskiDescentTransitions C D).map i j ≫ chartOverlapFst C (p C D) j i =
      stableMarkedDescentPoint D (w ≫ left C D i j ≫ C.f i)
        (w ≫ left C D i j) (w ≫ right C D i j)
        (Category.assoc _ _ _) (by rw [Category.assoc, sharedBase])
        (w ≫ chartOverlapFst C (p C D) i j) (Category.assoc _ _ _) := by
  change w ≫ zariskiDescentTransition C D i j ≫ chartOverlapFst C (p C D) j i = _
  rw [zariskiDescentTransition_fst]
  exact (stableMarkedDescentPoint_precomp D _ _ _ rfl (sharedBase C D i j) _ rfl w).symm

/-- The original ordered sections agree on every scheme overlap. -/
theorem zariskiDescentTransitions_marks (i j : C.I₀) (k : Fin n) :
    chartOverlapMark C (zariskiDescentFamily C D) i j k ≫
      (zariskiDescentTransitions C D).map i j =
    (pullbackSymmetry (C.f i) (C.f j)).hom ≫
      chartOverlapMark C (zariskiDescentFamily C D) j i k := by
  let w := chartOverlapMark C (zariskiDescentFamily C D) i j k
  let x := pullback.fst (C.f i) (C.f j)
  let y := pullback.snd (C.f i) (C.f j)
  have h₁ : w ≫ left C D i j = x := by
    rw [← Category.assoc, chartOverlapMark_fst, Category.assoc,
      (zariskiDescentFamily C D i).prestable.section_eq, Category.comp_id]
  have h₂ : w ≫ right C D i j = y := pullback.lift_snd _ _ _
  have h₃ : w ≫ chartOverlapFst C (p C D) i j =
      x ≫ (zariskiDescentFamily C D i).prestable.marks k := chartOverlapMark_fst C _ _ _ _
  have hq : w ≫ left C D i j ≫ C.f i = x ≫ C.f i :=
    (Category.assoc _ _ _).symm.trans (congrArg (fun a => a ≫ C.f i) h₁)
  apply pullback.hom_ext
  · change (w ≫ (zariskiDescentTransitions C D).map i j) ≫
      chartOverlapFst C (p C D) j i = _
    rw [Category.assoc w, zariskiDescentTransitions_fst_on]
    calc
      _ = stableMarkedDescentPoint D (x ≫ C.f i) x y rfl pullback.condition.symm
          (x ≫ (zariskiDescentFamily C D i).prestable.marks k) (by
            rw [Category.assoc, (zariskiDescentFamily C D i).prestable.section_eq, Category.comp_id]) :=
        stableMarkedDescentPoint_congr D hq h₁ h₂ h₃
      _ = y ≫ (zariskiDescentFamily C D j).prestable.marks k :=
        stableMarkedDescentPoint_mark D _ x y rfl pullback.condition.symm k
      _ = _ := by
        rw [Category.assoc (pullbackSymmetry (C.f i) (C.f j)).hom, chartOverlapMark_fst,
          pullbackSymmetry_hom_comp_fst_assoc]
  · change (w ≫ (zariskiDescentTransitions C D).map i j) ≫ right C D j i =
      ((pullbackSymmetry (C.f i) (C.f j)).hom ≫ _) ≫ right C D j i
    have hj : chartOverlapMark C (zariskiDescentFamily C D) j i k ≫ right C D j i =
        pullback.snd (C.f j) (C.f i) := pullback.lift_snd _ _ _
    rw [Category.assoc, (zariskiDescentTransitions C D).left, h₁, Category.assoc, hj]
    exact (pullbackSymmetry_hom_comp_snd (C.f i) (C.f j)).symm

end WP.AlgebraicGeometry.MarkedCurves
