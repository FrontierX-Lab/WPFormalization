import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinSpecial
import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeComplement

/-! Retain the smoothing function in the analytic branch of a nodal pair. -/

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

include C in
theorem node_pair_branch [IsLocallyNoetherian S] (m : Point Z)
    (hn : j (m o) ∉ (p).smoothLocus) :
    ∃ A : LocalPair F j m, ∀ᶠ y in around (Smoothing.special C m),
      A.parameter (y ≫ C.v) = pull y C.smoothing := by
  have hx : pull (m ≫ C.n) (first C.smoothing) = 0 := branch_zero F C m hn false
  have hy : pull (m ≫ C.n) (second C.smoothing) = 0 := branch_zero F C m hn true
  let l := relativeAffineNodeProjection C.smoothing
  obtain ⟨D,hD,hd,hd'⟩ := affine_branch C.v ((m ≫ C.n) ≫ l)
  have hb (u : Point Z) : ((u ≫ C.n) ≫ l) ≫ C.v = u ≫ j ≫ p := by
    simp only [C.projection_eq,Category.assoc,l]
  rw [hb] at hD hd
  refine ⟨{
    X := fun u => pull (u ≫ C.n) (first C.smoothing)
    Y := fun u => pull (u ≫ C.n) (second C.smoothing)
    parameter := fun s => pull (D s) C.smoothing
    left := hx
    right := hy
    unique := node_unique F C m
    regular := ?_
    image := ?_
  },hd'.mono fun y hy => congrArg (fun v => pull v C.smoothing) hy⟩
  · obtain ⟨d,h₀,he⟩ := nonsplit F C m hx hy
    have hl := value_tendsto ((point_self m).comp (C.n ≫ l)) d
    have hd'' := (tendsto_around.mpr (((point_self m).comp C.n).comp l)).eventually hd'
    filter_upwards [node_ordinary F C m hn,hd'',hl.eventually_ne h₀] with u hu hu' hu''
    refine ⟨value_tendsto ((point_self u).comp C.n) _,
      value_tendsto ((point_self u).comp C.n) _,?_,?_,hu,?_⟩
    · rintro f a rfl ha
      exact ⟨value_analytic (ha.comp C.n) _,value_analytic (ha.comp C.n) _⟩
    · have hd₁ : D (u ≫ j ≫ p) = special C u := by
        rw [← hb,show D (((u ≫ C.n) ≫ l) ≫ C.v) = (u ≫ C.n) ≫ l from hu',Category.assoc]
      rw [coordinates_product F C,hd₁]
    intro hs hz
    have he' := he u hu'' hs
    have he₁ : D (u ≫ j ≫ p) = special C u := by
      rw [← hb,show D (((u ≫ C.n) ≫ l) ≫ C.v) = (u ≫ C.n) ≫ l from hu',Category.assoc]
    rw [he₁,← coordinates_product F C] at hz
    exact (mul_ne_zero he'.1 he'.2 hz).elim
  intro U hU
  obtain ⟨A,hA,ha,_⟩ := affine_branch C.n m
  have hl := (here ha).2.1
  rw [hA] at hl
  obtain ⟨r,hr,hr'⟩ := model_image C.smoothing (m ≫ C.n) hx hy
    (ha.and ((tendsto_around.mpr hl).eventually hU))
  have hl' := (here hd).2.1
  rw [hD] at hl'
  refine ⟨r,hr,?_⟩
  filter_upwards [hd,(tendsto_around.mpr hl').eventually hr'] with s hs hs' a b ha' hb' he _
  obtain ⟨w,hw,hw',hw₁,hw₂⟩ := hs' a b ha' hb' he
  refine ⟨A w,hw.2,?_,?_,?_⟩
  · rw [← hb,hw.1.1,hw',hs.1]
  · rw [hw.1.1,hw₁]
  rw [hw.1.1,hw₂]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
