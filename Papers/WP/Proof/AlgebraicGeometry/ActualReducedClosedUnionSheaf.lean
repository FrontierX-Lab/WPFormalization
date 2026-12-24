import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedUnionAffineSections
import Mathlib.Topology.Sheaves.Limits
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! The structure sheaf of the two-part closed union is the pullback of
the pushforward sheaves of its actual closed parts over their intersection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}}

/-- The actual structure sheaf of a closed subscheme pushed to the ambient scheme. -/
abbrev closedPartSheaf (I : X.IdealSheafData) : X.carrier.Sheaf CommRingCat :=
  (TopCat.Sheaf.pushforward CommRingCat I.subschemeι.base).obj I.subscheme.toSheafedSpace.sheaf

/-- The ambient structure sheaf restricts along the actual closed immersion. -/
def closedPartSheaf_restrict (I : X.IdealSheafData) :
    X.toSheafedSpace.sheaf ⟶ closedPartSheaf I :=
  ⟨I.subschemeι.c⟩

/-- The actual inclusion of closed subschemes gives the corresponding
restriction between their pushed-forward structure sheaves. -/
def closedPartSheaf_inclusion {I J : X.IdealSheafData} (h : I ≤ J) :
    closedPartSheaf I ⟶ closedPartSheaf J :=
  ⟨{
    app U := idealSheafClosedInclusion_app h U.unop
    naturality := by
      intro U V f
      change I.subscheme.presheaf.map ((TopologicalSpace.Opens.map I.subschemeι.base).op.map f) ≫
          idealSheafClosedInclusion_app h V.unop =
        idealSheafClosedInclusion_app h U.unop ≫
          J.subscheme.presheaf.map ((TopologicalSpace.Opens.map J.subschemeι.base).op.map f)
      unfold idealSheafClosedInclusion_app
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map] }⟩

/-- The structure sheaf is the actual sheaf pullback for a schematic closed union. -/
theorem closedUnion_sheaf_isPullback (I J : X.IdealSheafData) (hIJ : I ⊓ J = ⊥) :
    IsPullback (closedPartSheaf_restrict I) (closedPartSheaf_restrict J)
      (closedPartSheaf_inclusion (le_sup_left : I ≤ I ⊔ J))
      (closedPartSheaf_inclusion (le_sup_right : J ≤ I ⊔ J)) := by
  let f := closedPartSheaf_inclusion (le_sup_left : I ≤ I ⊔ J)
  let g := closedPartSheaf_inclusion (le_sup_right : J ≤ I ⊔ J)
  have hs (K : X.IdealSheafData) (h : K ≤ I ⊔ J) :
      closedPartSheaf_restrict K ≫ closedPartSheaf_inclusion h =
        closedPartSheaf_restrict (I ⊔ J) := by
    apply (TopCat.Sheaf.forget CommRingCat X.carrier).map_injective
    apply NatTrans.ext
    funext U
    exact subschemeι_app_inclusion h U.unop
  have hcomm : closedPartSheaf_restrict I ≫ f = closedPartSheaf_restrict J ≫ g :=
    (hs I le_sup_left).trans (hs J le_sup_right).symm
  let c := pullback.lift (closedPartSheaf_restrict I) (closedPartSheaf_restrict J) hcomm
  have hBasis : TopologicalSpace.Opens.IsBasis
      (Set.range (fun U : X.affineOpens => (U : X.Opens))) := by
    rw [show Set.range (fun U : X.affineOpens => (U : X.Opens)) = {U | IsAffineOpen U} by
      ext U
      simp [Scheme.affineOpens]]
    exact X.isBasis_affineOpens
  have : IsIso c := TopCat.Sheaf.isIso_iff_isIso_basis hBasis (fun U => by
    let F := TopCat.Sheaf.forget CommRingCat X.carrier
    let E := (evaluation _ CommRingCat).obj (op (U : X.Opens))
    let Ev := F ⋙ E
    let : PreservesLimit (cospan f g) F :=
      preservesLimit_of_createsLimit_and_hasLimit _ _
    let : PreservesLimit (cospan (F.map f) (F.map g)) E := evaluation_preservesLimit _ _
    have hP : IsPullback (Ev.map (pullback.fst f g)) (Ev.map (pullback.snd f g))
        (Ev.map f) (Ev.map g) := E.map_isPullback (F.map_isPullback (IsPullback.of_hasPullback f g))
    let hA := closedUnion_affineSections_isPullback I J hIJ U
    have h₁ : Ev.map c ≫ Ev.map (pullback.fst f g) = I.subschemeι.app U := by
      rw [← Ev.map_comp, pullback.lift_fst]
      rfl
    have h₂ : Ev.map c ≫ Ev.map (pullback.snd f g) = J.subschemeι.app U := by
      rw [← Ev.map_comp, pullback.lift_snd]
      rfl
    let e := hA.isoIsPullback _ _ hP
    have he : Ev.map c = e.hom := hP.hom_ext
      (h₁.trans (IsPullback.isoIsPullback_hom_fst _ _ hA hP).symm)
      (h₂.trans (IsPullback.isoIsPullback_hom_snd _ _ hA hP).symm)
    change IsIso (Ev.map c)
    rw [he]
    infer_instance)
  exact IsPullback.of_iso_pullback ⟨hcomm⟩ (asIso c) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)

/-- The actual sections form the closed-union pullback on every ambient
open, by the sheaf condition and the affine basis. -/
theorem closedUnion_sections_isPullback (I J : X.IdealSheafData) (hIJ : I ⊓ J = ⊥)
    (U : X.Opens) :
    IsPullback (I.subschemeι.app U) (J.subschemeι.app U)
      (idealSheafClosedInclusion_app (le_sup_left : I ≤ I ⊔ J) U)
      (idealSheafClosedInclusion_app (le_sup_right : J ≤ I ⊔ J) U) := by
  let f := closedPartSheaf_inclusion (le_sup_left : I ≤ I ⊔ J)
  let g := closedPartSheaf_inclusion (le_sup_right : J ≤ I ⊔ J)
  let F := TopCat.Sheaf.forget CommRingCat X.carrier
  let E := (evaluation _ CommRingCat).obj (op U)
  let : PreservesLimit (cospan f g) F := preservesLimit_of_createsLimit_and_hasLimit _ _
  let : PreservesLimit (cospan (F.map f) (F.map g)) E := evaluation_preservesLimit _ _
  exact E.map_isPullback (F.map_isPullback (closedUnion_sheaf_isPullback I J hIJ))

end WP.AlgebraicGeometry.MarkedCurves
