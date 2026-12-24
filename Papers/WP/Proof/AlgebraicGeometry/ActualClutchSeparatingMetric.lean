import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingTrace
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedFundamentalIntegral

/-! The restricted norms are the original Hermitian metrics. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating

open ComplexEtale ComplexEtale.Pieces

local notation "pt" => Spec (CommRingCat.of ℂ)
variable {g h m n d e : ℕ} {ι κ : Type}
    {Y : ι → Family g (m + 1)} {Z : κ → Family h (n + 1)}
    {P : Pieces Y d} {Q : Pieces Z e}
    (u : Cutoff P) (v : Cutoff Q)
    {i : Index Y} {j : Index Z} {x : Model d} {y : Model e}

variable (R : P.Pairs) (S : Q.Pairs)
    {N M : ℕ} {J L : Type}

theorem left_norm (U : Cutoffs P J) (V : FiniteCover Q M)
    (hx : x ∈ (P i).coordinates.domain) (hy : y ∈ (Q j).coordinates.domain) (t : Fin m) :
    (∑ᶠ a, ∑ b, leftTrace (U.piece a) (V.normalized S b) i j x y t) =
      U.normSq R t.castSucc i x := by
  simp only [left_trace _ _ R S hx hy,← Finset.mul_sum,V.partition S hy,mul_one]
  rfl

theorem right_norm (U : FiniteCover P N) (V : Cutoffs Q L)
    (hx : x ∈ (P i).coordinates.domain) (hy : y ∈ (Q j).coordinates.domain) (t : Fin n) :
    (∑ᶠ b, ∑ a, rightTrace (U.normalized R a) (V.piece b) i j x y t) =
      V.normSq S t.castSucc j y := by
  simp only [right_trace _ _ R S hx hy,← Finset.sum_mul,U.partition R hx,one_mul]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
