import Papers.WP.Proof.AlgebraicGeometry.ActualClutchResidualPointOrLine

/-! A collision gives an actual Cartesian projective line containing the two distinct markings. -/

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

theorem collision_line [IsAlgClosed K]
    (A : M g (n + 1)) [IsAffine A.base] [IsReduced A.base] (hr : 2 < 2 * g + n)
    (i : Fin n) (x : pt K ⟶ A.base)
    (hx : x ≫ A.family.prestable.marks 0 ≫ ((@system g n g n hr).obj A).c =
      x ≫ ((@system g n g n hr).obj A).old.prestable.marks i) :
    let D := (@system g n g n hr).obj A
    ∃ (j : L ⟶ A.family.prestable.curve) (u v : pt K ⟶ L),
      IsPullback j π D.c (x ≫ D.old.prestable.marks i) ∧
      u ≫ π = 𝟙 _ ∧ v ≫ π = 𝟙 _ ∧ u ≠ v ∧
      u ≫ j = x ≫ A.family.prestable.marks 0 ∧
      v ≫ j = x ≫ A.family.prestable.marks i.succ := by
  intro D
  let a := x ≫ A.family.prestable.marks 0
  let b := x ≫ A.family.prestable.marks i.succ
  let t := x ≫ D.old.prestable.marks i
  have ha : a ≫ D.c = t := (Category.assoc _ _ _).trans hx
  have hb : b ≫ D.c = t := by unfold b t; rw [Category.assoc,D.marks]
  have hd : a ≠ b := by
    intro e
    let z := IsLocalRing.closedPoint K
    apply Set.disjoint_left.mp (A.family.prestable.disjoint (Fin.succ_ne_zero i).symm)
      (Set.mem_range_self (x z))
    exact ⟨x z,congrArg (fun f : pt K ⟶ A.family.prestable.curve => f z) e.symm⟩
  have H : PointOrLine D.c a := system_pointOrLine g n g n hr A x
  unfold PointOrLine at H
  rw [ha] at H
  rcases H with H|⟨j,H⟩
  · let m := H.lift b (𝟙 _) (hb.trans (Category.id_comp _).symm)
    have hm : m ≫ 𝟙 _ = 𝟙 _ := H.lift_snd _ _ _
    rw [Category.comp_id] at hm
    have eq : m ≫ a = b := H.lift_fst _ _ _
    rw [hm, Category.id_comp] at eq
    exact (hd eq).elim
  let u := H.lift a (𝟙 _) (ha.trans (Category.id_comp _).symm)
  let v := H.lift b (𝟙 _) (hb.trans (Category.id_comp _).symm)
  have hu : u ≫ j = a := H.lift_fst _ _ _
  have hv : v ≫ j = b := H.lift_fst _ _ _
  refine ⟨j,u,v,H,H.lift_snd _ _ _,H.lift_snd _ _ _,?_,hu,hv⟩
  intro e
  exact hd (hu.symm.trans ((congrArg (· ≫ j) e).trans hv))

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
