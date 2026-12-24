import Papers.WP.Proof.AlgebraicGeometry.ActualClutchPointOrLine

/-! The expansion theorem identifies the scheme fibre over each geometric image marking. -/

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

theorem PointOrLine.paste {f : X ⟶ Y} {k : U ⟶ V} {a : pt K ⟶ X}
    {i : X ⟶ U} {l : Y ⟶ V} (h : PointOrLine f a) (H : IsPullback i f k l) :
    PointOrLine k (a ≫ i) := by
  unfold PointOrLine
  rw [Category.assoc,H.w,← Category.assoc]
  rcases h with h|⟨j,h⟩
  · exact Or.inl (h.paste_horiz H)
  exact Or.inr ⟨_,h.paste_horiz H⟩

theorem expansion_pointOrLine [IsLocallyNoetherian S] [S.IsSeparated] [IsAlgClosed K]
    (F : StableMarkedCurveFamily S g 0) (s : S ⟶ F.prestable.curve)
    (hs : s ≫ F.prestable.projection = 𝟙 S) (y : pt K ⟶ S) :
    PointOrLine (actualUniversalExpansionToOriginal F s)
      (y ≫ (actualMarkedFamilyOfUniversalSection F s).prestable.marks 0) := by
  let A := (actualMarkedFamilyOfUniversalSection F s).prestable
  let a := cartesianMarks A.projection y A.marks A.section_eq 0
  let f := actualUniversalExpansionBaseChange F s hs y
  have h : PointOrLine f a := by
    rcases actualUniversalExpansionBaseChange_fieldGeometry F s hs y with e|⟨⟨J⟩,_⟩
    · let _ : IsIso f := e
      exact Or.inl (IsPullback.of_vert_isIso ⟨(Category.id_comp _).symm⟩)
    refine Or.inr ⟨J.j, ?_⟩
    have he : a ≫ f = actualContractionBaseChangedMark F.prestable.projection s hs y :=
      actualUniversalExpansionBaseChange_mark F s hs y
    rw [he]
    exact J.cartesian
  have H := h.paste (actualUniversalExpansionBaseChange_isPullback F s hs y)
  rw [show a ≫ pullback.fst A.projection y = y ≫ A.marks 0 from
    cartesianMarks_fst A.projection y A.marks A.section_eq 0] at H
  exact H

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
