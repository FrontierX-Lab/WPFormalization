import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCommonFrameMap
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedPowerOverlapValue

/-! Evaluation of the original graded ring on a chosen frame and every subopen. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open scoped DirectSum
namespace Coefficients

variable {X : Scheme.{0}} {M : X.Modules} {ι κ : Type}
    (O : ι → X.Opens) (F : Frames M O) (P : κ → X.Opens)
    (G : Frames M P) (hO : iSup O = ⊤) (hP : iSup P = ⊤)
    {i : ι} {j : κ} {V : X.Opens}

def coord (hi : V ≤ O i) : actualZariskiLineSectionRing O (change O F) →+* Γ(X, V) :=
  (openCoefficientRestriction (le_inf le_top hi)).comp
    (actualZariskiLineSectionRing_chart O (change O F) i)

theorem coord_scalar (hi : V ≤ O i) (s : Γ(X, ⊤)) :
    coord O F hi (actualZariskiLineSectionRing_structureMap O (change O F) s) =
      openCoefficientRestriction le_top s := by
  unfold coord
  rw [RingHom.comp_apply, actualZariskiLineSectionRing_chart_structureMap]
  exact RingHom.congr_fun (openCoefficientRestriction_trans inf_le_left
    (le_inf le_top hi)).symm s

theorem coord_of (hi : V ≤ O i) {d : ℕ}
    (x : actualZariskiLinePowerSections O (change O F) d) :
    coord O F hi (DirectSum.of (actualZariskiLinePowerSections O (change O F)) d x) =
      ValuedPower.value x i hi := by
  unfold coord
  rw [RingHom.comp_apply, actualZariskiLineSectionRing_chart_of]

theorem coord_iso (hi : V ≤ O i) (hj : V ≤ P j)
    (hf : ∀ s : Γ(M,V), actualOpenFrameSections (F i) hi s = actualOpenFrameSections (G j) hj s)
    (x : actualZariskiLineSectionRing O (change O F)) :
    coord O F hi x = coord P G hj ((viaIso O F P G hO hP (Iso.refl M)).hom x) := by
  let f := actualRankOneSectionRing_isoOfSheafIso O F P G (Iso.refl M) hO hP
  suffices h : coord O F hi = (coord P G hj).comp f.toRingEquiv.toRingHom from
    RingHom.congr_fun h x
  apply DirectSum.ringHom_ext
  intro d s
  let q := actualRankOnePowerSections_isoOfSheafIso O F P G (Iso.refl M) hO hP d
  have he := ValuedPower.overlap O F P G hO hP s i j hi hj
  rw [hf, LinearEquiv.apply_symm_apply, one_pow, one_mul] at he
  let t := DirectSum.of (actualZariskiLinePowerSections O (change O F)) d s
  have ht : f t = DirectSum.of (actualZariskiLinePowerSections P (change P G)) d (q s) :=
    actualRankOneSectionRing_isoOfSheafIso_of O F P G (Iso.refl M) hO hP d s
  change coord O F hi t = coord P G hj (f t)
  rw [ht, coord_of, coord_of]
  exact he

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
