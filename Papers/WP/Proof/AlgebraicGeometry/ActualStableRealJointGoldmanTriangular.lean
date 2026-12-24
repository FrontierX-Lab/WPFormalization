import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCartan

/-! Differentiation of the triangular frame over the reflected half-plane coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

namespace Goldman
namespace Periods
open scoped Matrix.Norms.Elementwise



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)



open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP


def four : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t => !![t.1,t.2.1; t.2.2.1,t.2.2.2]
      map_add' := by
        intro X Y
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      map_smul' := by
        intro c X
        ext i j
        fin_cases i <;> fin_cases j <;> rfl }

theorem entries_derivative {a b c d : ℝ → ℝ} {x y u v : ℝ}
    (ha : HasDerivAt a x 0) (hb : HasDerivAt b y 0)
    (hc : HasDerivAt c u 0) (hd : HasDerivAt d v 0) :
    HasDerivAt (fun t => !![a t,b t; c t,d t] : ℝ → Mat) !![x,y; u,v] 0 :=
  four.hasFDerivAt.comp_hasDerivAt 0 (ha.prodMk (hb.prodMk (hc.prodMk hd)))

def triangular (x s : ℝ) : Mat := !![s,-x / s; 0,s⁻¹]

def triangularForm (s u v : ℝ) := sl ((v : ℂ) / s - Complex.I * (u / (2 * s ^ 2) : ℝ))
  (u / (2 * s ^ 2))

theorem triangular_identity (x s u v : ℝ) (hs : s ≠ 0) :
    !![v,(-u * s - -x * v) / s ^ 2; 0,-v / s ^ 2] =
      triangular x s * triangularForm s u v := by
  have hv : (v : ℂ) / s = (↑(v / s) : ℂ) := (Complex.ofReal_div _ _).symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [triangular,triangularForm,hv,sl,Matrix.mul_apply,Fin.sum_univ_two,
      -Complex.ofReal_div] <;> field_simp
  all_goals ring

theorem triangular_derivative {x s : ℝ → ℝ} {u v : ℝ}
    (hx : HasDerivAt x u 0) (hs : HasDerivAt s v 0) (hn : s 0 ≠ 0) :
    HasDerivAt (fun t => triangular (x t) (s t))
      (triangular (x 0) (s 0) * triangularForm (s 0) u v) 0 := by
  rw [← triangular_identity _ _ _ _ hn]
  exact entries_derivative hs (hx.neg.div hs hn) (hasDerivAt_const _ _) (hs.inv hn)
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
