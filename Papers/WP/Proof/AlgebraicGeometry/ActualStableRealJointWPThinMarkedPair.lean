import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinLineCenter

/-! Construction of a centered relative disk about a retained label. -/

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

variable [IsAffine S] [IsAffine Z]

theorem marked_pair (j : Z ⟶ F.prestable.curve) [IsOpenImmersion j] [Smooth (j ≫ p)]
    (m : Point Z) (i : Fin n) (hm : m ≫ j = (m ≫ j ≫ p) ≫ F.prestable.marks i)
    {R : Type} [CommRing R] (N : Z ⟶ line R) [Etale N]
    (v : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion v] (he : j ≫ p = N ≫ foot R ≫ v) :
    Nonempty (LocalPair F j m) := by
  obtain ⟨t,ht,ht'⟩ := moving_mark F j m i hm
  let a := fun z : Point Z => coordinate (z ≫ N)
  let b := fun s => a (t s)
  have hb : b (m ≫ j ≫ p) = a m := congrArg a ht
  have hu := line_unique (j ≫ p) N v he m b
  have h₀ := (here ht').2.1
  rw [ht] at h₀
  have hc := centered_mark F j m i hm t h₀ (ht'.mono fun _ h => h.1) a hu
  refine ⟨{
    X := fun u => a u - b (u ≫ j ≫ p)
    Y := fun _ => 0
    parameter := fun _ => 0
    left := sub_eq_zero.mpr hb.symm
    right := rfl
    unique := ?_
    regular := ?_
    image := ?_
  }⟩
  · have h := (tendsto_around.mpr ((point_self m).comp (j ≫ p))).eventually ht'
    filter_upwards [hc,h] with y hy ht₁
    have h' := (point_self y).comp (j ≫ p)
    have h₂ := tendsto_around.mp ((tendsto_around.mpr ht₁.2.1).comp (tendsto_around.mpr h'))
    refine ⟨(value_tendsto ((point_self y).comp N) (MvPolynomial.X 0)).sub
      (value_tendsto (h₂.comp N) (MvPolynomial.X 0)),tendsto_const_nhds,?_,mul_zero _,?_,
      fun _ _ => ⟨rfl,hy.mp⟩⟩
    · intro f z hz ha
      have h₃ := ht₁.2.2 _ z (congrArg (fun u : Point Z => u ≫ j ≫ p) hz) (ha.comp (j ≫ p))
      exact ⟨(value_analytic (ha.comp N) (MvPolynomial.X 0)).sub
        (value_analytic (h₃.comp N) (MvPolynomial.X 0)),analyticAt_const⟩
    intro hn
    refine ⟨?_,fun h₃ => hn.elim (fun h₄ => h₄ (hy.mpr h₃)) (fun h₄ => h₄ rfl)⟩
    change y o ∈ j ⁻¹ᵁ (p).smoothLocus
    rw [Scheme.Hom.preimage_smoothLocus_eq,Scheme.Hom.smoothLocus_eq_top]
    trivial
  · obtain ⟨U,hU,h⟩ := hu
    exact ⟨U,hU,fun u hu' w hw h' h₁ _ => h u hu' w hw h' h₁⟩
  intro U hU
  have h : Tendsto b (around (m ≫ j ≫ p)) (𝓝 (b (m ≫ j ≫ p))) :=
    value_tendsto ((here ht').2.1.comp N) (MvPolynomial.X 0)
  obtain ⟨r,hr,hr'⟩ := line_image (j ≫ p) N v he m b hb h U hU
  refine ⟨r,hr,?_⟩
  filter_upwards [hr'] with s hs x y hx _ _ hy
  obtain ⟨u,hu',hu₁,hu₂⟩ := hs x hx
  exact ⟨u,hu',hu₁,hu₂,(hy rfl).symm⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
