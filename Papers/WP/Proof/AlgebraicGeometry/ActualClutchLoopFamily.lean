import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopPrestable

/-! Clutching two marks on the same stable field family increases its genus by one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
open SepTree.Cutting
namespace Pinch

variable (C : StableMarkedCurveFamily (pt K) g (n + 2))
local notation "σ" => C.prestable.marks
local notation "q" => C.prestable.projection
variable (P : Pinch C.prestable.projection (C.prestable.marks 0) (C.prestable.marks 1))
variable {L : Type} [Field L]

theorem retained_extension (y : pt L ⟶ pt K) :
    fibreMarks (pointed C P) y =
      fun i => fibreMarks C.prestable y i.succ.succ ≫ fibreMap y P.m P.over_base := by
  funext i
  symm
  apply pullback.hom_ext
  · rw [Category.assoc,fibreMap_fst,← Category.assoc,first_projection,Category.assoc]
    exact (first_projection (pointed C P) y i).symm
  rw [Category.assoc,fibreMap_snd,second_projection]
  exact (second_projection (pointed C P) y i).symm

theorem stable : HasFiniteGeometricAutomorphisms (pointed C P) := by
  intro M _ _ y
  let _ : Algebra K M := (Spec.preimage y).hom.toAlgebra
  have hy : Spec.algebraMap K M = y := Spec.map_preimage y
  rw [← hy,retained_extension]
  let u := Spec.algebraMap K M
  let Q := actualBase C P M
  exact finite_retained (fibreMarks C.prestable u) Q
    (C.prestable.geometricFibres M u) (second_projection _ _)
    (C.stable M u) (survives (cartesianStableFamily C u) Q)

def family : StableMarkedCurveFamily (pt K) (g + 1) n := ⟨pointed C P,stable C P⟩

theorem family_marks (i : Fin n) :
    (family C P).prestable.marks i = (σ) i.succ.succ ≫ P.m := rfl

end Pinch

variable (C : StableMarkedCurveFamily (pt K) g (n + 2))

def pinch [IsAlgClosed K] : Pinch C.prestable.projection (C.prestable.marks 0)
    (C.prestable.marks 1) := (exists_pinch C (show (0 : Fin (n + 2)) ≠ 1 from zero_ne_one)).some

def join [IsAlgClosed K] : StableMarkedCurveFamily (pt K) (g + 1) n :=
  Pinch.family C (pinch C)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
