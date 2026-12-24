import Papers.WP.Proof.AlgebraicGeometry.ActualRealRelabelPairs

/-! Relabelling the universal spans preserves the conormal frame transition functions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Relabel

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}



variable (σ : Equiv.Perm (Fin n)) {P : Pieces Y d} (R : P.Pairs)
    (h : StableMarkedFamilyOver.chartAtlas Y) (hr : 2 < 2 * g + n)
variable [∀ i, LocallyOfFiniteType (Y i).ground]

open Pieces

set_option maxHeartbeats 2200000 in
-- Reduce the two comparison schemes and their Cartesian conormal pullbacks.
theorem frame (b : Bool) (k : Fin n) (a : Arrow R) (x : RealModel d) :
    ((realMarked (pairs σ R h hr)).line k (realFrames (pairs σ R h hr) k)).changeFrame
      ((inclusion σ R h hr b).onArrow a) x =
      ((realMarked R).line (labels σ b k) (realFrames R (labels σ b k))).changeFrame a x := by
  cases b <;> rfl

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Relabel
