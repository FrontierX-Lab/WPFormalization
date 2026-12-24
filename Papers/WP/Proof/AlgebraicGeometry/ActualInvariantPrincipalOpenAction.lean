import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-! The finite action on an invariant principal open comes from localization. -/

noncomputable section

namespace WP.NefFoundations

variable {B G : Type*} [CommRing B] [Group G] [MulSemiringAction G B]

private def awayTranslate (d : B) (hFixed : ∀ g : G, g • d = d) (g : G) :
    Localization.Away d →+* Localization.Away d := by
  let translate := (algebraMap B (Localization.Away d)).comp (MulSemiringAction.toRingHom G B g)
  have hUnit : IsUnit (translate d) := by
    change IsUnit (algebraMap B (Localization.Away d) (g • d))
    rw [hFixed g]
    exact IsLocalization.Away.algebraMap_isUnit d
  exact IsLocalization.Away.lift d hUnit

private theorem awayTranslate_algebraMap (d : B) (hFixed : ∀ g : G, g • d = d) (g : G) (b : B) :
    awayTranslate d hFixed g (algebraMap B (Localization.Away d) b) =
      algebraMap B (Localization.Away d) (g • b) :=
  by
    unfold awayTranslate
    rw [IsLocalization.Away.lift_eq]
    rfl

private theorem awayTranslate_one (d : B) (hFixed : ∀ g : G, g • d = d) :
    awayTranslate d hFixed 1 = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  ext b
  simp only [RingHom.comp_apply, RingHom.id_apply, awayTranslate_algebraMap, one_smul]

private theorem awayTranslate_mul (d : B) (hFixed : ∀ g : G, g • d = d) (g h : G) :
    awayTranslate d hFixed (g * h) =
      (awayTranslate d hFixed g).comp (awayTranslate d hFixed h) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  ext b
  simp only [RingHom.comp_apply, awayTranslate_algebraMap, mul_smul]

/-- The action on the actual localization at an invariant element. -/
@[instance_reducible] def invariantPrincipalOpenAction (d : B) (hFixed : ∀ g : G, g • d = d) :
    MulSemiringAction G (Localization.Away d) where
  smul g x := awayTranslate d hFixed g x
  one_smul x := DFunLike.congr_fun (awayTranslate_one d hFixed) x
  mul_smul g h x := DFunLike.congr_fun (awayTranslate_mul d hFixed g h) x
  smul_zero g := map_zero (awayTranslate d hFixed g)
  smul_add g x y := map_add (awayTranslate d hFixed g) x y
  smul_one g := map_one (awayTranslate d hFixed g)
  smul_mul g x y := map_mul (awayTranslate d hFixed g) x y

theorem invariantPrincipalOpenAction_algebraMap (d : B) (hFixed : ∀ g : G, g • d = d)
    (g : G) (b : B) :
    letI := invariantPrincipalOpenAction d hFixed
    g • algebraMap B (Localization.Away d) b = algebraMap B (Localization.Away d) (g • b) :=
  awayTranslate_algebraMap d hFixed g b

end WP.NefFoundations
