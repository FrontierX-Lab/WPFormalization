import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeSumPolynomial

/-! Reading the four terms with direct-sum curvature in the original closed
top form and in the compact integral for every integration cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

open Matrix MeasureTheory

namespace Atlas.FramedCover

open StableReal ComplexEtale Realization

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "Idx" => Index (families st)

variable (U : FramedCover) (i : Idx) (z : (P i).coordinates.domain)

def sumRepresentative (A : RealMat (Model d)) : ComplexForms (Model d) :=
  (48 : ℂ)⁻¹ • sumPolynomial A (doubled A)

theorem sumRepresentative_eq :
    sumRepresentative (U.curvature i z) = (U.curvature i z ^ 9).trace :=
  (U.sum_reduction i z).symm

theorem closed_sum (w : RealModel d) (u : Fin 18 → RealModel d)
    (hw : complexify d w ∈ (P i).coordinates.domain) :
    (U.traceClosed factor).val.val i w u =
      (chFactor * readExterior (complexify d ∘ u)
        ((48 : ℂ)⁻¹ • sumPolynomial (U.curvature i ⟨_,hw⟩) (U.sumCurvature i ⟨_,hw⟩))).re := by
  rw [traceClosed_apply,extended_in _ _ _ _ hw,sumTop_full,chFactor_eq,U.sum_reduction]

theorem traceNumber_sum {N : ℕ} (V : (P).FiniteCover N) :
    U.traceNumber = U.integrateTrace V sumRepresentative := by
  rw [U.traceNumber_ninth V,integrateTrace,integrateTrace]
  refine Finset.sum_congr rfl fun k _ => ?_
  apply integral_congr_ae
  filter_upwards with w
  unfold density
  split
  · dsimp only
    rw [sumRepresentative_eq]
  rfl

end Atlas.FramedCover

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
