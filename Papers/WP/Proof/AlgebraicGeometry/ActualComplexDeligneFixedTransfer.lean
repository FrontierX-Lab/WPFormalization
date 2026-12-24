import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFlatTransfer

/-! Transfer the actual moving point between upper charts. -/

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

open SmoothingDensity

namespace Projection

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P) (i : Index Z)
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "p₀" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family (F.onIndex i))))

open Fibre

open Pieces.Moving.FibreIntegral.Relative LogCorrection

variable (R : P.Pairs) {S : Q.Pairs}
    {j : Index Z} {x y : Model e}

theorem fixed_transfer
    (hx : x ∈ (Q i).coordinates.domain) (hy : y ∈ (Q j).coordinates.domain)
    (a : Q.curve i x ⟶ Q.curve j y)
    {C : StableMarkedCurveFamily k g n}
    (v : P.curve (F.onIndex j) (F.onChart j y) ⟶ C) :
    ∃ u : P.curve (F.onIndex i) (F.onChart i x) ⟶ C,
      (F.fixed i hx u).point = (F.fixed j hy v).point := by
  let D := F.fixed j hy v
  let _ := reduced_piece Q i
  obtain ⟨t,ht⟩ := D.reindex (Q.family i) ((Q i).coordinates.point x)
    ((Q i).coordinates.ground_eq hx) a
  let u := (F.contracted i hx).symm ≫ t
  have he : F.contracted i hx ≫ u = t := by
    change _ ≫ Groupoid.inv _ ≫ _ = _
    simp
  refine ⟨u,?_⟩
  unfold fixed
  rw [he]
  exact ht

end Projection
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
