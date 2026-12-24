import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinLocalPair

/-! Separation and ordinary points in a nodal coordinate model. -/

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

variable [IsAffine S] [IsAffine Z] {j : Z ⟶ F.prestable.curve} [Etale j]
    (C : ActualRelativeStandardNodeChart F.prestable.projection j)

omit [Etale j] in
theorem node_unique (m : Point Z) :
    ∃ U ∈ around m, ∀ u ∈ U, ∀ w ∈ U, u ≫ j ≫ p = w ≫ j ≫ p →
      pull (u ≫ C.n) (first C.smoothing) = pull (w ≫ C.n) (first C.smoothing) →
      pull (u ≫ C.n) (second C.smoothing) = pull (w ≫ C.n) (second C.smoothing) → u = w := by
  let l := relativeAffineNodeProjection C.smoothing
  obtain ⟨B,_,_,hb⟩ := affine_branch C.n m
  obtain ⟨D,_,_,hd⟩ := affine_branch C.v (m ≫ C.n ≫ l)
  have h := (tendsto_around.mpr ((point_self m).comp (C.n ≫ l))).eventually hd
  refine ⟨_,hb.and h,?_⟩
  intro u hu w hw he hx hy
  have ht : u ≫ C.n ≫ l = w ≫ C.n ≫ l := by
    have h₁ : (u ≫ C.n ≫ l) ≫ C.v = (w ≫ C.n ≫ l) ≫ C.v := by
      simpa only [Category.assoc,C.projection_eq,l] using he
    exact hu.2.symm.trans ((congrArg D h₁).trans hw.2)
  have ht' : u ≫ C.n = w ≫ C.n := by
    apply point_ext C.smoothing _ hx hy
    rw [Category.assoc,Category.assoc]
    exact ht
  exact hu.1.symm.trans ((congrArg B ht').trans hw.1)

omit [IsAffine S] in
theorem node_ordinary [IsLocallyNoetherian S] (m : Point Z)
    (hn : j (m o) ∉ (p).smoothLocus) :
    ∀ᶠ u in around m, pull (u ≫ C.n) (first C.smoothing) ≠ 0 ∨
      pull (u ≫ C.n) (second C.smoothing) ≠ 0 → regularAt F j u := by
  have ha : ∀ᶠ u in around m, ∀ i, u ≫ j ≠ (u ≫ j ≫ p) ≫ F.prestable.marks i := by
    rw [eventually_all]
    intro i
    apply avoid_mark F j m i
    rintro ⟨s,hs⟩
    exact hn (hs ▸ mark_regular F i s)
  filter_upwards [ha] with u hu h
  refine ⟨?_,fun ⟨i,hi⟩ => hu i hi⟩
  by_contra h'
  exact h.elim (fun e => e (branch_zero F C u h' false)) (fun e => e (branch_zero F C u h' true))

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
