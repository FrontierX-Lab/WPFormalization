import Papers.WP.Proof.AlgebraicGeometry.ActualClutchFixedTailLift
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDetachedDrop
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchCartesianRestrict
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchCanonicalDrop

/-! The first marking can be forgotten on every reduced affine chart, naturally in the chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable TopologicalSpace SepTree.Cutting
open StableMarkedFamilyOver
local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)

variable {g n : ℕ} (h : 2 < 2 * g + (n + 1)) (F : DropSystem (g + 1) n)

include h in
private theorem exists_residual (A : M g (n + 1 + 1)) [IsAffine A.base] [IsReduced A.base]
    (U : Tail A) :
    ∃ (D : Drop A.family) (l : D.old.prestable.curve ⟶ (F.obj U.obj).old.prestable.curve),
      IsClosedImmersion l ∧ D.c ≫ l = U.i ≫ (F.obj U.obj).c ∧
      l ≫ (F.obj U.obj).old.prestable.projection = D.old.prestable.projection := by
  let _ : IsNoetherian A.base := ⟨⟩
  let _ : Finite (irreducibleComponents A.base) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  exact detach_drop A.family (fixed A.ground) U.family U.i U.j U.hi U.hj U.meet U.cover U.marks
    A.ground h (F.obj U.obj)

set_option maxHeartbeats 1100000 in
-- Pass the comparison through the contraction of the joined model on both charts.
def system_succ (h : 2 < 2 * g + (n + 1)) (F : DropSystem (g + 1) n) : DropSystem g (n + 1) where
  obj A _ _ := (exists_residual h F A (exists_tail A).some).choose
  map {A B} _ _ _ _ a := by
    let U := (exists_tail A).some
    let V := (exists_tail B).some
    let D := (exists_residual h F A U).choose
    let E := (exists_residual h F B V).choose
    change Compatible a D E
    obtain ⟨l,_,hc,hl⟩ := (exists_residual h F A U).choose_spec
    obtain ⟨l',_,hd,hl'⟩ := (exists_residual h F B V).choose_spec
    obtain ⟨b,hb,hi⟩ := U.lift V a
    obtain ⟨w,hw,he⟩ := F.map b
    rw [hb] at hw
    let _ := chart_reduced D.old
    let _ : IsReduced (pullback E.old.prestable.projection a.baseMap) :=
      chart_reduced (cartesianStableFamily E.old a.baseMap)
    refine restrict_cartesian D.over_base E.over_base hl hl' a.square hw ?_
    rw [← Category.assoc,hc,Category.assoc,he,← Category.assoc,hi,Category.assoc,hd]

/-- A compatible global contraction for every stable range, over the original reduced,
locally Noetherian affine chart. The first section is removed and all other sections survive. -/
def system (g n : ℕ) (hr : 2 < 2 * g + n) : DropSystem g n := by
  induction n generalizing g with
  | zero => exact system_one (by omega)
  | succ n ih => exact system_succ hr (ih (g + 1) (by omega))

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
