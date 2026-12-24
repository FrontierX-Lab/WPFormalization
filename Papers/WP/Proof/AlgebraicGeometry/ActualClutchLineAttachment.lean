import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSectionAcrossPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchMarkValuationOpen

/-! The section meets the exceptional fibre in its actual scheme theoretic point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable StableMarkedFamilyOver

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)

variable {S T X Y U V : Scheme.{0}} {g n : ℕ}

open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints

variable {K : Type} [Field K] {W Z : Scheme.{0}}
local notation "L" => projectiveLine K
local notation "π" => NonzeroProjectiveLine.lineStructureMorphism K


open TopologicalSpace WP.Geometry.ComponentStability WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange

local notation "P" => Scheme.Modules.pullback

open SepTree.Cutting

theorem Away.section_at_mark [IsAlgClosed K] [CharZero K]
    (F : StableMarkedCurveFamily (pt K) g n) [IsReduced F.prestable.curve]
    [IsNoetherian F.prestable.curve] (t : Fin n)
    (c : X ⟶ F.prestable.curve) [IsProper c] [Surjective c]
    (h : Away c (F.prestable.marks t)) :
    ∃ i : F.prestable.curve ⟶ X, i ≫ c = 𝟙 _ ∧ IsClosedImmersion i := by
  let _ := stableMarked_section_isClosedImmersion F t
  let _ := F.prestable.proper
  let _ : F.prestable.curve.IsSeparated :=
    ⟨by rw [← terminal.comp_from F.prestable.projection]; infer_instance⟩
  obtain ⟨U,hU,z,hz,he⟩ := stable_mark_valuation F t
  obtain ⟨i,hi⟩ := h.section_of_valuation (stable_mark_dense F t) U z he
  have _ : IsClosedImmersion (i ≫ c) := by rw [hi]; infer_instance
  exact ⟨i,hi,IsClosedImmersion.of_comp i c⟩

theorem Away.attach {c : X ⟶ Y} {s : S ⟶ Y} (h : Away c s)
    (i : Y ⟶ X) (hi : i ≫ c = 𝟙 _)
    (j : Z ⟶ X) (p : Z ⟶ S) (hj : IsPullback j p c s) :
    ∃ b : S ⟶ Z, b ≫ p = 𝟙 _ ∧ IsPullback s b i j ∧
      Set.range i ∪ Set.range j = Set.univ := by
  have he : (s ≫ i) ≫ c = 𝟙 _ ≫ s := by
    rw [Category.assoc, hi, Category.comp_id, Category.id_comp]
  let b := hj.lift (s ≫ i) (𝟙 _) he
  have hb : b ≫ p = 𝟙 _ := hj.lift_snd _ _ _
  have hw : s ≫ i = b ≫ j := (hj.lift_fst _ _ _).symm
  refine ⟨b,hb,?_,?_⟩
  · apply IsPullback.of_bot _ hw hj
    rw [hb, hi]
    exact IsPullback.of_vert_isIso ⟨by simp⟩
  apply Set.eq_univ_iff_forall.mpr
  intro x
  by_cases hx : c x ∈ Set.range s
  · obtain ⟨y,hy⟩ := hx
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback hj x y hy.symm
    exact Or.inr ⟨z,hz⟩
  let a := X.fromSpecResidueField x
  have hc : a ≫ c ≫ i = a := by
    refine h _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, hi, Category.comp_id]
    intro w
    rw [← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, hi, Category.comp_id,
      Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    exact hx
  let w := IsLocalRing.closedPoint (X.residueField x)
  refine Or.inl ⟨(a ≫ c) w,?_⟩
  rw [← Scheme.Hom.comp_apply, Category.assoc, hc]
  exact Scheme.fromSpecResidueField_apply x w

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
