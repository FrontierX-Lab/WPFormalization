import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLineConormal

/-! At a collision the original pulled-back cotangent map vanishes. -/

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

set_option maxHeartbeats 1500000 in
-- Transport both original markings through the same embedded fibre line.
theorem collision_zero [IsAlgClosed K]
    (A : M g (n + 1)) [IsAffine A.base] [IsReduced A.base] (hr : 2 < 2 * g + n)
    (i : Fin n) (x : pt K ⟶ A.base)
    (hx : x ≫ A.family.prestable.marks 0 ≫ ((@system g n g n hr).obj A).c =
      x ≫ ((@system g n g n hr).obj A).old.prestable.marks i) :
    let D := (@system g n g n hr).obj A
    (P x).map (conormalMap (D.old.prestable.marks i) (A.family.prestable.marks i.succ)
      D.c (𝟙 _) ((D.marks i).trans (Category.id_comp _).symm)) = 0 := by
  intro D
  let _ : CharZero K := actualPointedPrestableGeometricFibre_charZero x
    (A.ground ≫ Spec.algebraMap ℚ ℂ)
  obtain ⟨j,u,v,H,hu,hv,_,ha,hb⟩ := collision_line A hr i x hx
  obtain ⟨l,hl,hj,hπ⟩ := D.line_fibre i x j H
  have hm := line_fibre_mark A.family x l hπ 0 u hu (by rw [hj]; exact ha)
  have hn := line_fibre_mark A.family x l hπ i.succ v hv (by rw [hj]; exact hb)
  have hne := line_mark_nondegenerate (cartesianStableFamily A.family x)
    l i u v hm hn (IsLocalRing.closedPoint K)
  have hi := line_mark_conormal A.family i.succ x j v hb l hj hne hn
  exact conormal_constant_bottom _ _ v D.c j x _ hb hi (π ≫ x)
    (H.w.trans (Category.assoc _ _ _).symm)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
