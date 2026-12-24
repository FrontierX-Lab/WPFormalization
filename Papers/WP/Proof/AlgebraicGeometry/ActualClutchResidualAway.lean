import Papers.WP.Proof.AlgebraicGeometry.ActualClutchOneMarkAway

/-! Restrict off-image cancellation along the closed inclusion of the residual curve. -/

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
private theorem compatible_residual (A : M g (n + 1 + 1)) [IsAffine A.base] [IsReduced A.base]
    (U : Tail A) :
    ∃ (D : Drop A.family) (l : D.old.prestable.curve ⟶ (F.obj U.obj).old.prestable.curve),
      IsClosedImmersion l ∧ D.c ≫ l = U.i ≫ (F.obj U.obj).c ∧
      l ≫ (F.obj U.obj).old.prestable.projection = D.old.prestable.projection := by
  let _ : IsNoetherian A.base := ⟨⟩
  let _ : Finite (irreducibleComponents A.base) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  exact detach_drop A.family (fixed A.ground) U.family U.i U.j U.hi U.hj U.meet U.cover U.marks
    A.ground h (F.obj U.obj)

theorem successor_away (A : M g (n + 1 + 1)) [IsAffine A.base] [IsReduced A.base]
    (ih : ∀ (B : M (g + 1) (n + 1)) [IsAffine B.base] [IsReduced B.base],
      (F.obj B).AwayImage) :
    ((system_succ h F).obj A).AwayImage := by
  let U := (exists_tail A).some
  let D := (compatible_residual h F A U).choose
  obtain ⟨l,hl,hc,_⟩ := (compatible_residual h F A U).choose_spec
  let _ := U.first
  have he : D.c ≫ l = U.i ≫ (F.obj U.obj).c := hc
  change Away D.c (A.family.prestable.marks 0 ≫ D.c)
  have hv : Away (F.obj U.obj).c (U.family.prestable.marks 0 ≫ (F.obj U.obj).c) := ih U.obj
  refine hv.restrict U.i l l.isClosedEmbedding.injective he ?_
  rw [Category.assoc, he, ← Category.assoc]
  exact congrArg (· ≫ (F.obj U.obj).c) (U.marks 0).symm

theorem system_away (d k : ℕ) (g n : ℕ) (hr : 2 < 2 * g + n)
    (A : M g (n + 1)) [IsAffine A.base] [IsReduced A.base] :
    ((@system d k g n hr).obj A).AwayImage := by
  induction n generalizing g with
  | zero => exact one_away (by omega) A
  | succ n ih => exact successor_away hr _ A (fun B _ _ => ih _ (by omega) B)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
