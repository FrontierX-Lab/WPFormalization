import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreMixedRaw

/-! Integrability and evaluation after removing the target cutoff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch
open Forget

variable {g n r k d e M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family r k}
    {P : Pieces Y d} {Q : Pieces Z e} {R : P.Pairs} {S : Q.Pairs}
    {F : LocalMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}
    {D : Subdivision e M N} {h : e = d + 1}




variable (hr : Regular F) (h : e = d + 1) (U : FiniteCover P N) (V : FiniteCover Q M)
    (β : (realDiagram S).forms 4) (j : Fin N) (x : RealModel d)

local notation "B₀" => subdivision h U V hr


def coefficient (i : Fin M) (a b : Fin (2 * d)) (y : Parameter) : ℝ :=
  mixed h (rawFour h V B₀ β i j (x,y)) (a,b)

def columnSum (a b : Fin (2 * d)) : ℝ :=
  ∑ i, ∫ y, coefficient hr h U V β j x i a b y ∂parameterMeasure

theorem raw_integral
    (hc : ∀ i a b, Integrable (coefficient hr h U V β j x i a b) parameterMeasure) :
    mixedAt h V B₀ β j x := by
  intro i
  refine integrable_pi_iff.mpr ?_
  rintro ⟨a,b⟩
  refine ((hc i a b).const_mul ((U.normalized R j).realWeight x)).congr ?_
  refine Eventually.of_forall fun y => ?_
  simp only [coefficient,extract_four hr h U V β, map_smul, Pi.smul_apply,smul_eq_mul]

theorem column_entries (a b : Fin (2 * d)) :
    entries h V B₀ β j x a b =
      (U.normalized R j).realWeight x * columnSum hr h U V β j x a b := by
  unfold entries columnSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [extract_four hr h U V β i j (x,y)]
  rfl

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
