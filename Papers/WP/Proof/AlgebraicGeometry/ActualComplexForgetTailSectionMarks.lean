import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailSplit
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchCollisionAttachment

/-! The geometric section carries every marking away from the collision. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Tail

open WP.Geometry.Prestable Clutch.Contract
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

variable {S : Scheme.{0}} {g n : ℕ} {F : StableMarkedCurveFamily S g n}
    {D : StableMarkedCurveFamily S 0 3} {G : StableMarkedCurveFamily S g (n + 1)} {t : Fin n}

open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open SepTree.Cutting StableMarkedFamilyOver

variable {K : Type} [Field K]
local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)
local notation "L" => projectiveLine K
local notation "π" => NonzeroProjectiveLine.lineStructureMorphism K
local notation "C" => complexTrinionStableFamily (𝟙 (pt ℂ))

theorem residual_marks {A : StableMarkedCurveFamily S g (n + 1)}
    (E : Drop A) (h : E.AwayImage) (t : Fin n) (x : pt K ⟶ S)
    (hx : x ≫ A.prestable.marks 0 ≫ E.c = x ≫ E.old.prestable.marks t) :
    let R := cartesianStableFamily A x
    let B := cartesianStableFamily E.old x
    let c := fibreMap x E.c E.over_base
    ∀ (i : B.prestable.curve ⟶ R.prestable.curve), i ≫ c = 𝟙 _ →
      ∀ s : Fin n, s ≠ t → R.prestable.marks s.succ = B.prestable.marks s ≫ i := by
  intro R B c i hi s hs
  have he : R.prestable.marks s.succ ≫ c = B.prestable.marks s := by
    change cartesianMarks _ _ A.prestable.marks A.prestable.section_eq s.succ ≫
      fibreMap x E.c E.over_base = cartesianMarks _ _
        E.old.prestable.marks E.old.prestable.section_eq s
    apply pullback.hom_ext
    · rw [Category.assoc, fibreMap_fst, ← Category.assoc, cartesianMarks_fst,
        Category.assoc, E.marks, cartesianMarks_fst]
    rw [Category.assoc, fibreMap_snd, cartesianMarks_snd, cartesianMarks_snd]
  have ha : Away c (B.prestable.marks t) := E.fibre_away h t x hx
  apply ha
  · rw [Category.assoc, hi, Category.comp_id, he]
  intro w
  rw [← Scheme.Hom.comp_apply, he]
  exact Set.disjoint_left.mp (B.prestable.disjoint hs) (Set.mem_range_self w)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Tail
