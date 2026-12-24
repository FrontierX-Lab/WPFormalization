import Papers.WP.Proof.AlgebraicGeometry.ActualClutchChartDrop
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedFibreCover
import Papers.WP.Proof.AlgebraicGeometry.ActualFinitelyPresentedRelativeClosedFibreIso
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! Invertibility on a geometric fibre for arbitrary pullback presentations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable SepTree.Cutting

local notation:max "pt " R:max => Spec (CommRingCat.of R)

variable {S T U X Y Z : Scheme.{0}} {g n : ℕ}
variable {V W : Scheme.{0}} {f : X ⟶ Y} {q : Y ⟶ S}

def IsoAt (f : X ⟶ Y) (q : Y ⟶ S) (y : T ⟶ S) : Prop :=
  IsIso (pullback.fst (pullback.fst q y) f)

theorem IsoAt.apply {y : T ⟶ S} (h : IsoAt f q y)
    {a : W ⟶ Y} {b : W ⟶ T} (H : IsPullback a b q y)
    {i : V ⟶ W} {j : V ⟶ X} (K : IsPullback i j a f) : IsIso i := by
  let _ : IsIso (pullback.fst (pullback.fst q y) f) := h
  have L : IsPullback H.isoPullback.hom a (pullback.fst q y) (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨H.isoPullback_hom_fst.trans (Category.comp_id a).symm⟩
  have A := K.paste_horiz L
  rw [Category.comp_id] at A
  rw [← Category.comp_id i, ← H.isoPullback.hom_inv_id, ← Category.assoc,
    ← A.isoPullback_hom_fst]
  infer_instance

theorem isoAt_of_pullback {y : T ⟶ S} {i : V ⟶ pullback q y} {j : V ⟶ X}
    (H : IsPullback i j (pullback.fst q y) f) (h : IsIso i) : IsoAt f q y := by
  unfold IsoAt
  rw [← H.isoPullback_inv_fst]
  infer_instance

theorem IsoAt.change {u : U ⟶ S} {y : T ⟶ U} (h : IsoAt f q (y ≫ u))
    {a : W ⟶ Y} {b : W ⟶ U} (H : IsPullback a b q u)
    {i : V ⟶ W} {j : V ⟶ X} (K : IsPullback i j a f) : IsoAt i b y := by
  let P := (IsPullback.of_hasPullback b y).paste_horiz H
  let Q := (IsPullback.of_hasPullback (pullback.fst b y) i).paste_vert K
  exact h.apply P Q

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
