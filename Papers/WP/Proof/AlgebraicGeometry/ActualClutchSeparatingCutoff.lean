import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingMetric

/-! Normalize each product chart by the total mass of ordered glued comparisons. -/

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
    {i : Index Y} {j : Index Z} {x : Model d} {y : Model e}
    {N M : ℕ} (U : FiniteCover P N) (V : FiniteCover Q M)
    (R : P.Pairs) (S : Q.Pairs)

open MeasureTheory WP.Geometry.Cohomology

def total (i : Index Y) (j : Index Z) (x : Model d) (y : Model e) : ℝ :=
  ∑ a, ∑ b, weight (U.piece a) (V.piece b) i j x y

theorem total_eq (hx : x ∈ (P i).coordinates.domain) (hy : y ∈ (Q j).coordinates.domain) :
    total U V i j x y = U.total R i x * V.total S j y := by
  simp only [total,product_weight _ _ R S hx hy, FiniteCover.total, ← Finset.mul_sum,
    ← Finset.sum_mul]

include R S in
theorem total_pos (hx : x ∈ (P i).coordinates.domain) (hy : y ∈ (Q j).coordinates.domain) :
    0 < total U V i j x y := by
  rw [total_eq U V R S hx hy]
  exact mul_pos (U.positive R hx) (V.positive S hy)

def normalized (a : Fin N) (b : Fin M) (x : RealModel d) (y : RealModel e) : ℝ :=
  (U.piece a).realWeight x * (V.piece b).realWeight y /
    total U V (U.piece a).target (V.piece b).target (complexify d x) (complexify e y)

theorem normalized_eq (a : Fin N) (b : Fin M) (x : RealModel d) (y : RealModel e) :
    normalized U V a b x y =
      (U.normalized R a).realWeight x * (V.normalized S b).realWeight y := by
  let u := U.piece a
  let v := V.piece b
  let p := complexify d x
  let q := complexify e y
  change u.weight p * v.weight q / total U V u.target v.target p q =
    (u.weight p / U.total R u.target p) * (v.weight q / V.total S v.target q)
  by_cases hp : u.weight p = 0
  · rw [hp,zero_mul,zero_div,zero_div,zero_mul]
  by_cases hq : v.weight q = 0
  · rw [hq,mul_zero,zero_div,zero_div,mul_zero]
  rw [total_eq U V R S (u.inside (u.supported _ hp)) (v.inside (v.supported _ hq)),
    div_mul_div_comm]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
