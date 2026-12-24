import Papers.WP.Proof.AlgebraicGeometry.ActualClutchCollisionAttachment

/-! Only one section can agree with the inverse off the omitted mark. -/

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

theorem Away.section_unique {c : X ⟶ Y} {s : S ⟶ Y} [IsSeparated c]
    [IsReduced Y] [IsClosedImmersion s] (h : Away c s) (hd : Dense (Set.range s)ᶜ)
    (i i' : Y ⟶ X) (hi : i ≫ c = 𝟙 _) (hi' : i' ≫ c = 𝟙 _) : i' = i := by
  let B : Y.Opens := ⟨(Set.range s)ᶜ,s.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let _ : IsDominant B.ι := ⟨by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact hd⟩
  apply ext_of_isDominant_of_isSeparated c (hi'.trans hi.symm) B.ι
  apply h
  · rw [Category.assoc, Category.assoc, hi, hi']
  intro w
  rw [← Scheme.Hom.comp_apply, Category.assoc, hi', Category.comp_id]
  exact w.property

theorem collision_section_unique
    (A : M g (n + 1)) [IsAffine A.base] [IsReduced A.base] (hr : 2 < 2 * g + n)
    (t : Fin n) (x : pt K ⟶ A.base)
    (hx : x ≫ A.family.prestable.marks 0 ≫ ((@system g n g n hr).obj A).c =
      x ≫ ((@system g n g n hr).obj A).old.prestable.marks t) :
    let D := (@system g n g n hr).obj A
    let G := cartesianStableFamily A.family x
    let F := cartesianStableFamily D.old x
    let c := fibreMap x D.c D.over_base
    ∀ (i i' : F.prestable.curve ⟶ G.prestable.curve), i ≫ c = 𝟙 _ → i' ≫ c = 𝟙 _ → i' = i := by
  intro D G F c i i' hi hi'
  let _ : IsReduced F.prestable.curve := actualPointedPrestableGeometricFibre_isReduced
    D.old.prestable x
  let _ := stableMarked_section_isClosedImmersion F t
  let _ := G.prestable.proper
  let _ : IsSeparated c := by
    have _ : IsSeparated (c ≫ F.prestable.projection) := by
      change IsSeparated (fibreMap x D.c D.over_base ≫ pullback.snd D.old.prestable.projection x)
      rw [fibreMap_snd]
      exact inferInstanceAs (IsSeparated G.prestable.projection)
    exact IsSeparated.of_comp c F.prestable.projection
  have ho : Away c (F.prestable.marks t) := D.fibre_away (system_away g n g n hr A) t x hx
  exact Away.section_unique (X := G.prestable.curve) (Y := F.prestable.curve) (c := c) ho
    (stable_mark_dense F t) i i' hi hi'

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
