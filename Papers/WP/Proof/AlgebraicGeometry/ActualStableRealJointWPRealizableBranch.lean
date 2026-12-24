import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableTwoValues
/-! Two specializations in a family with a singular central curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Topology
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale Sheet Smoothing Forget.Fibre.Jet PencilSlice

local notation "o" => IsLocalRing.closedPoint ℂ
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {I : Type} {L : Filter I}


attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

variable {S Z : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection
local notation "X" => F.prestable.curve

variable [IsAffine S] [IsAffine Z] {j : Z ⟶ F.prestable.curve} [Etale j]
    (C : ActualRelativeStandardNodeChart F.prestable.projection j)

include C in
theorem specialize [IsLocallyNoetherian S] (m : Point Z) (hn : j (m o) ∉ (p).smoothLocus)
    {u : I → Point S} (hu : PointLimit u L (m ≫ j ≫ p)) :
    ∃ (w : Point Z) (b c : I → Point Z), regularAt F j w ∧
      PointLimit b L m ∧ PointLimit c L w ∧
      ∀ᶠ i in L, b i ≫ j ≫ p = u i ∧ c i ≫ j ≫ p = u i := by
  have hx : pull (m ≫ C.n) (first C.smoothing) = 0 := branch_zero F C m hn false
  have hy : pull (m ≫ C.n) (second C.smoothing) = 0 := branch_zero F C m hn true
  let D := relativeAffineNodeProjection C.smoothing
  have hz : pull ((m ≫ C.n) ≫ D) C.smoothing = 0 := by
    rw [Category.assoc]
    exact (coordinates_product F C m).symm.trans (by rw [hx,zero_mul])
  have hb (y : Point Z) : ((y ≫ C.n) ≫ D) ≫ C.v = y ≫ j ≫ p := by
    simp only [C.projection_eq,Category.assoc,D]
  obtain ⟨T,hT,ht,_⟩ := affine_branch C.v ((m ≫ C.n) ≫ D)
  rw [hb] at hT ht
  have hd := (here ht).2.1
  rw [hT] at hd
  have hl := (tendsto_around.mpr hd).comp (tendsto_around.mpr hu)
  obtain ⟨A,hA,ha,_⟩ := affine_branch C.n m
  have h₀ := (here ha).2.1
  rw [hA] at h₀
  obtain ⟨w,b,c,hw,hw',hlt,hlw,hb',hc'⟩ :=
    two_limits C.smoothing (m ≫ C.n) hx hy hz (tendsto_around.mp hl)
      ((ha.and (near_near ha)).and ((tendsto_around.mpr h₀).eventually (node_ordinary F C m hn)))
  have hr : regularAt F j (A w) := hw.2 (Or.inl (by rwa [hw.1.1.1]))
  have hlt' := tendsto_around.mpr hlt
  have hlw' := tendsto_around.mpr hlw
  refine ⟨A w,A ∘ b,A ∘ c,hr,tendsto_around.mp ((tendsto_around.mpr h₀).comp hlt'),
    tendsto_around.mp ((tendsto_around.mpr hw.1.1.2.1).comp hlw'),?_⟩
  filter_upwards [hlt'.eventually ha,hlw'.eventually
    (hw.1.2.mono fun _ h => h.1),(tendsto_around.mpr hu).eventually ht]
    with i hi hi' hu'
  · constructor
    · rw [← hb,Function.comp_apply,hi.1,hb']
      exact hu'.1
    · rw [← hb,Function.comp_apply,hi',hc']
      exact hu'.1

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
