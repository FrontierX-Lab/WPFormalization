import Papers.WP.Proof.AlgebraicGeometry.ActualClutchExpansionPointOrLine

/-! The one-mark contraction has precisely the expansion fibres. -/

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

theorem one_pointOrLine [IsAlgClosed K] (h : 2 < 2 * g) (A : M g 1) [A.base.IsSeparated]
    (x : pt K ⟶ A.base) :
    PointOrLine (drop_one h A).c (x ≫ A.family.prestable.marks 0) := by
  let B := (retainPoint h).obj A
  let _ : B.family.base.IsSeparated := inferInstanceAs A.base.IsSeparated
  let Z := B.expandSection
  obtain ⟨u,hu⟩ := (retainPoint_map_bijective h (F := Z) (G := A)).2 (B.recoverSection h).hom
  change (retainPoint h).map u = (B.recoverSection h).hom at hu
  have hb : u.baseMap = 𝟙 A.base :=
    (congrArg (fun v => v.val.baseMap) hu).trans (B.recoverSection_base h)
  let _ : IsIso u.baseMap := by
    rw [hb]
    exact inferInstanceAs (IsIso (𝟙 A.base))
  let _ : IsIso u.totalMap := u.square.isIso_fst_of_isIso inferInstance
  let c := (forgetContraction h).app A
  let f := actualUniversalExpansionToOriginal B.family.family B.point
  have he : u.totalMap ≫ c = f := by
    have he' : u.totalMap ≫ c =
        (forgetContraction h).app Z ≫ ((retainPoint h).map u).val.totalMap :=
      (forgetContraction h).naturality u
    rw [he',hu]
    exact B.recoverSection_contraction h
  have H : IsPullback u.totalMap f c (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩
  have hp : PointOrLine f (x ≫ Z.family.prestable.marks 0) :=
    expansion_pointOrLine B.family.family B.point B.section_eq x
  have hm : (x ≫ Z.family.prestable.marks 0) ≫ u.totalMap = x ≫ A.family.prestable.marks 0 := by
    rw [Category.assoc, u.marks, hb]
    exact congrArg (x ≫ ·) (Category.id_comp (A.family.prestable.marks 0))
  have hq := hp.paste H
  rw [hm] at hq
  exact hq

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
