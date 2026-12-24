import Papers.WP.Proof.AlgebraicGeometry.ActualClutchExpansionAway

/-! Full faithfulness identifies the one-mark contraction with the expansion map off its point. -/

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

def Drop.AwayImage {A : StableMarkedCurveFamily S g (n + 1)} (D : Drop A) : Prop :=
  Away D.c (A.prestable.marks 0 ≫ D.c)

theorem one_away (h : 2 < 2 * g) (A : M g 1) [A.base.IsSeparated] :
    (drop_one h A).AwayImage := by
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
  have ha : Away f B.point := expansion_away B.family.family B.point B.section_eq
  change Away c (A.family.prestable.marks 0 ≫ c)
  refine ha.restrict (inv u.totalMap) (𝟙 _) (fun _ _ e => e) ?_ ?_
  · rw [← he, IsIso.inv_hom_id_assoc, Category.comp_id]
  · exact Category.comp_id _

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
