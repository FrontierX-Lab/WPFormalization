import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativeSection
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativePoint
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchMarkedNoncollision

/-! The derivative vanishes only at an actual collision. Its different zero sets are disjoint. -/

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

namespace Projection

open Forget.Derivative WP.Geometry.SectionConormal Collision

variable {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}
    (F : Projection H Q P) {S : Q.Pairs} (R : P.Pairs)

def collides (H : DropSystem g n) (Q : Pieces Z e) (i : Index Z) (t : Fin n)
    (x : Model e) : Prop :=
  let D := model H Q i
  let y := (Q i).coordinates.point x
  y ≫ (Q.family i).family.prestable.marks 0 ≫ D.c = y ≫ D.old.prestable.marks t

open WP.Geometry.SectionConormal.Comparison

set_option maxHeartbeats 1200000 in
-- The two points are originally given in the comparison scheme and the source chart.
theorem nonzero_iff (i : Index Z) (t : Fin n) {x : Model e} (hx : x ∈ (Q i).coordinates.domain) :
    F.density i t x ≠ 0 ↔
    let D := model H Q i
    IsIso ((Scheme.Modules.pullback ((Q i).coordinates.point x)).map
      (conormalMap (D.old.prestable.marks t) ((Q.family i).family.prestable.marks t.succ)
        D.c (𝟙 _) ((D.marks t).trans (Category.id_comp _).symm))) := by
  unfold density coefficient
  rw [value_iff,intrinsic]
  rw [(F i).left x hx]

variable (hr : 2 < 2 * g + n) (F' : Projection (stableSystem hr) Q P)

theorem zero_collides (i : Index Z) (t : Fin n) {x : Model e} (hx : x ∈ (Q i).coordinates.domain)
    (hz : F'.density i t x = 0) : collides (stableSystem hr) Q i t x := by
  by_contra h
  let _ := reduced_piece Q i
  exact ((F'.nonzero_iff i t hx).mpr (Clutch.Contract.nonzero (Q.family i) hr t
    ((Q i).coordinates.point x) h)) hz

theorem collision_unique {i : Index Z} {t u : Fin n} {x : Model e}
    (ht : collides H Q i t x) (hu : collides H Q i u x) : t = u := by
  by_contra he
  let z := IsLocalRing.closedPoint ℂ
  let y := (Q i).coordinates.point x
  let D := model H Q i
  have h : y ≫ D.old.prestable.marks u = y ≫ D.old.prestable.marks t := Eq.trans (Eq.symm hu) ht
  apply Set.disjoint_left.mp (D.old.prestable.disjoint he) (Set.mem_range_self (y z))
  exact ⟨y z,congrArg (fun f : k ⟶ D.old.prestable.curve => f z) h⟩

variable [∀ i, LocallyOfFiniteType (Y i).ground] [∀ i, LocallyOfFiniteType (Z i).ground]

theorem disjoint (S : Q.Pairs) (t u : Fin n) (h : t ≠ u) (i : Index Z) (x : RealModel e)
    (hx : x ∈ (realDiagram S).chart i) :
    (F'.derivative R S t).coord i x ≠ 0 ∨ (F'.derivative R S u).coord i x ≠ 0 := by
  by_contra! hz
  exact h (collision_unique (F'.zero_collides hr i t hx hz.1) (F'.zero_collides hr i u hx hz.2))

end Projection


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
