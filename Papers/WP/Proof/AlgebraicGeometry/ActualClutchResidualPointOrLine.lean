import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLineRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchOnePointOrLine

/-! The fibre above the removed mark is a point or projective line at every step. -/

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
private theorem line_residual (A : M g (n + 1 + 1)) [IsAffine A.base] [IsReduced A.base]
    (U : Tail A) :
    ∃ (D : Drop A.family) (l : D.old.prestable.curve ⟶ (F.obj U.obj).old.prestable.curve),
      IsClosedImmersion l ∧ D.c ≫ l = U.i ≫ (F.obj U.obj).c ∧
      l ≫ (F.obj U.obj).old.prestable.projection = D.old.prestable.projection := by
  let _ : IsNoetherian A.base := ⟨⟩
  let _ : Finite (irreducibleComponents A.base) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  exact detach_drop A.family (fixed A.ground) U.family U.i U.j U.hi U.hj U.meet U.cover U.marks
    A.ground h (F.obj U.obj)

variable {K : Type} [Field K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem successor_pointOrLine (A : M g (n + 1 + 1)) [IsAffine A.base] [IsReduced A.base]
    (x : pt K ⟶ A.base)
    (ih : ∀ (B : M (g + 1) (n + 1)) [IsAffine B.base] [IsReduced B.base] (y : pt K ⟶ B.base),
      PointOrLine (F.obj B).c (y ≫ B.family.prestable.marks 0)) :
    PointOrLine ((system_succ h F).obj A).c (x ≫ A.family.prestable.marks 0) := by
  let U := (exists_tail A).some
  let D := (line_residual h F A U).choose
  obtain ⟨l,hl,hc,_⟩ := (line_residual h F A U).choose_spec
  have he : D.c ≫ l = U.i ≫ (F.obj U.obj).c := hc
  change PointOrLine D.c (x ≫ A.family.prestable.marks 0)
  refine PointOrLine.restrict U.i l he ?_ ?_
  · have hm : U.family.prestable.marks 0 = A.family.prestable.marks 0 ≫ U.i := U.marks 0
    rw [Category.assoc,← hm]
    exact ih U.obj x
  intro j z hz
  refine line_factor U.i U.j U.cover j z ?_
  rw [hz,Category.assoc]
  have hd := disjoint_other U.meet
    (A.family.prestable.disjoint (Fin.castSucc_ne_last (0 : Fin (n + 1))))
  exact Set.disjoint_left.mp hd (Set.mem_range_self (x (IsLocalRing.closedPoint K)))

theorem system_pointOrLine (d k : ℕ) (g n : ℕ) (hr : 2 < 2 * g + n)
    (A : M g (n + 1)) [IsAffine A.base] [IsReduced A.base] (x : pt K ⟶ A.base) :
    PointOrLine ((@system d k g n hr).obj A).c (x ≫ A.family.prestable.marks 0) := by
  induction n generalizing g with
  | zero => exact one_pointOrLine (by omega) A x
  | succ n ih => exact successor_pointOrLine hr _ A x (fun B _ _ y => ih _ (by omega) B y)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
