import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDropUnchanged
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLineFibreLift
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDetachedCover

/-! The unchanged complement persists on geometric test fibres. -/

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

theorem Away.pull {c : X ⟶ Y} {s : S ⟶ Y} {i : U ⟶ X} {j : V ⟶ Y}
    {f : U ⟶ V} {t : T ⟶ V} {x : T ⟶ S}
    (h : Away c s) (H : IsPullback f i j c) (B : IsPullback t x j s) : Away f t := by
  intro W a b he ha
  refine H.hom_ext he ?_
  apply h
  · rw [Category.assoc, Category.assoc, ← H.w, ← Category.assoc, he, Category.assoc]
  rintro w ⟨z,hz⟩
  have e : j (f (a w)) = s z := by
    rw [← Scheme.Hom.comp_apply, H.w]
    exact hz.symm
  obtain ⟨y,hy,_⟩ := Scheme.exists_preimage_of_isPullback B _ _ e
  exact ha w ⟨y,hy⟩

theorem Drop.fibre_away {A : StableMarkedCurveFamily S g (n + 1)}
    (D : Drop A) (h : D.AwayImage) (i : Fin n) (x : T ⟶ S)
    (hx : x ≫ A.prestable.marks 0 ≫ D.c = x ≫ D.old.prestable.marks i) :
    Away (fibreMap x D.c D.over_base)
      ((cartesianStableFamily D.old x).prestable.marks i) := by
  let s := A.prestable.marks 0 ≫ D.c
  have hs : s ≫ D.old.prestable.projection = 𝟙 _ := by
    unfold s
    rw [Category.assoc, D.over_base, A.prestable.section_eq]
  have he : (cartesianStableFamily D.old x).prestable.marks i = Detach.sec x hs := by
    apply pullback.hom_ext
    · rw [Detach.sec_fst]
      exact (cartesianMarks_fst _ _ _ D.old.prestable.section_eq i).trans hx.symm
    rw [Detach.sec_snd]
    exact cartesianMarks_snd _ _ _ D.old.prestable.section_eq i
  rw [he]
  exact Away.pull h (fibreMap_pullback x D.c D.over_base) (Detach.sec_square x hs)

theorem Drop.fibre_line_square {A : StableMarkedCurveFamily S g (n + 1)}
    (D : Drop A) (i : Fin n) (x : pt K ⟶ S)
    (l : L ⟶ pullback A.prestable.projection x)
    (hπ : l ≫ pullback.snd A.prestable.projection x = π)
    (hj : IsPullback (l ≫ pullback.fst A.prestable.projection x)
      π D.c (x ≫ D.old.prestable.marks i)) :
    IsPullback l π (fibreMap x D.c D.over_base)
      ((cartesianStableFamily D.old x).prestable.marks i) := by
  let t := cartesianMarks D.old.prestable.projection x D.old.prestable.marks
    D.old.prestable.section_eq i
  have h : l ≫ fibreMap x D.c D.over_base = π ≫ t := by
    unfold t
    apply pullback.hom_ext
    · rw [Category.assoc, fibreMap_fst, ← Category.assoc, Category.assoc π,
        cartesianMarks_fst, hj.w]
    rw [Category.assoc, fibreMap_snd, hπ, Category.assoc, cartesianMarks_snd, Category.comp_id]
  apply IsPullback.of_right _ h (fibreMap_pullback x D.c D.over_base).flip
  unfold t
  rw [cartesianMarks_fst]
  exact hj

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
