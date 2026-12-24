import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinNodeLimit

/-! An actual node is isolated in a fixed fibre by the two analytic coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet

open Smoothing Forget.Fibre.Jet Polynomial PencilSlice


attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

local notation "o" => IsLocalRing.closedPoint ℂ

variable {S Z W : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

variable [IsAffine S] [IsAffine Z] {j : Z ⟶ F.prestable.curve}
    (C : ActualRelativeStandardNodeChart F.prestable.projection j)

theorem isolated_origin (m : Point Z) (hx : pull (m ≫ C.n) (first C.smoothing) = 0)
    (hy : pull (m ≫ C.n) (second C.smoothing) = 0) :
    ∀ᶠ u in around m, u ≫ j ≫ p = m ≫ j ≫ p →
      pull (u ≫ C.n) (first C.smoothing) = 0 →
      pull (u ≫ C.n) (second C.smoothing) = 0 → u = m := by
  let l := relativeAffineNodeProjection C.smoothing
  obtain ⟨B,_,_,hb⟩ := affine_branch C.n m
  obtain ⟨D,_,_,hd⟩ := affine_branch C.v (m ≫ C.n ≫ l)
  have hd₀ := here hd
  have hb₀ := here hb
  have h := (tendsto_around.mpr ((point_self m).comp (C.n ≫ l))).eventually hd
  filter_upwards [hb,h] with u hu hu' he hu₁ hu₂
  have ht : u ≫ C.n ≫ l = m ≫ C.n ≫ l := by
    have h₁ : (u ≫ C.n ≫ l) ≫ C.v = (m ≫ C.n ≫ l) ≫ C.v := by
      simpa only [Category.assoc,C.projection_eq,l] using he
    exact hu'.symm.trans ((congrArg D h₁).trans hd₀)
  have ht' : u ≫ C.n = m ≫ C.n := by
    apply point_ext C.smoothing _ (hu₁.trans hx.symm) (hu₂.trans hy.symm)
    rw [Category.assoc,Category.assoc]
    exact ht
  exact hu.symm.trans ((congrArg B ht').trans hb₀)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
