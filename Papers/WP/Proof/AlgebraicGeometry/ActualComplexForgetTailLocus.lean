import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailReconstruct
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchReducedCoincidence
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailCollisionSplit

/-! A three-point decomposition on the actual reduced locus of every collision. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Tail

open Scheme.IdealSheafData

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {A B C D S T U V W X : Scheme.{0}}

variable (A : Family g (n + 1)) [IsAffine A.base] [IsReduced A.base]
    (hr : 2 < 2 * g + n) (t : Fin n)

theorem split (h : collision hr A t) :
    Nonempty (Split (drop hr A).old t (cartesianStableFamily three A.ground) A.family) := by
  apply reconstruct A hr t h
  intro K _ _ x
  exact collision_split A hr t x (congrArg (x ≫ ·) h)

def meet (x : Point A.base) : Prop :=
  x ≫ A.family.prestable.marks 0 ≫ (drop hr A).c =
    x ≫ (drop hr A).old.prestable.marks t

theorem locus :
    ∃ (S : Scheme.{0}) (j : S ⟶ A.base) (F : StableMarkedCurveFamily S g n),
      IsClosedImmersion j ∧ IsReduced (cartesianStableFamily A.family j).prestable.curve ∧
      Nonempty (Split F t (cartesianStableFamily three (j ≫ A.ground))
        (cartesianStableFamily A.family j)) ∧
      ∀ x : Point A.base, meet A hr t x → ∃ y : Point S, y ≫ j = x := by
  let D := drop hr A
  let _ := D.old.prestable.proper
  obtain ⟨S,j,hj,hs,h,hf⟩ := reduced_coincidence D.old.prestable.projection
    (A.family.prestable.marks 0 ≫ D.c) (D.old.prestable.marks t)
    (by rw [Category.assoc,D.over_base,A.family.prestable.section_eq])
    (D.old.prestable.section_eq _)
  let _ : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian j
  let _ : IsAffine S := isAffine_of_isAffineHom j
  let B := A.pull j
  let _ : IsAffine B.base := inferInstanceAs (IsAffine S)
  let _ : IsReduced B.base := hs
  let _ : IsLocallyNoetherian B.base := B.noetherian
  let E := drop hr B
  have hc : collision hr B t := collision_of_map hr t (A.pullMap j) h
  exact ⟨S,j,E.old,hj,chart_reduced B.family,split B hr t hc,fun x hx => hf x hx⟩

end Tail


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
