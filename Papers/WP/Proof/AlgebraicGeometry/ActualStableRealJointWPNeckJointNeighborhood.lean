import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckJointBranch

/-! Every pair converging to an unmarked point lies in one fixed-radius disk. -/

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

open Metric
variable {R : Type} [CommRing R]
open WP.Geometry WP.AlgebraicGeometry.CurveGenus

theorem ordinary_joint_neighborhood [IsAffine S] [IsLocallyNoetherian S] (x : Point
  F.prestable.curve)
    [IsClosedImmersion (x ≫ p)] (hs : x o ∈ (p).smoothLocus)
    (ho : ∀ i, x ≠ (x ≫ p) ≫ F.prestable.marks i) :
    ∃ (A : CommRingCat.{0}) (j : Spec A ⟶ F.prestable.curve) (_ : IsOpenImmersion j)
      (m : Point (Spec A)), m ≫ j = x ∧ ∃ (t : Point (Spec A) → ℂ) (d : ℝ),
      Tendsto t (around m) (𝓝 0) ∧ 0 < d ∧ ∃ V ∈ around m,
      ∀ᶠ s in around (x ≫ p), ∃ a : ℂ → Point F.prestable.curve,
      (∀ w, a w ≫ p = s) ∧
      (∀ w ∈ closedBall (0 : ℂ) d,
        Brody.Plot a w ∧ ∀ i, a w ≠ s ≫ F.prestable.marks i) ∧
      ∀ u ∈ V, u ≫ j ≫ p = s → a (t u) = u ≫ j := by
  obtain ⟨A,R,j,m,N,v,hj,hN,hv,hm,he,_⟩ := line_open F x hs
  have h : m ≫ j ≫ p = x ≫ p := by rw [← Category.assoc,hm]
  let _ : IsClosedImmersion (m ≫ j ≫ p) := h.symm ▸ inferInstanceAs (IsClosedImmersion (x ≫ p))
  have ha := avoid_section F j m (by rw [h,hm]; exact ho)
  obtain ⟨t,d,ht,hd,V,hV,hb⟩ := ordinary_joint_branch (j ≫ p) N v he m _ ha
  refine ⟨A,j,hj,m,hm,t,d,ht,hd,V,hV,?_⟩
  rw [h] at hb
  filter_upwards [hb] with s hs'
  obtain ⟨a,hf,ho',he'⟩ := hs'
  refine ⟨fun z => a z ≫ j,fun z => (Category.assoc _ _ _).trans (hf z),?_,?_⟩
  · intro w hw
    obtain ⟨hg,hg'⟩ := ho' _ hw
    refine ⟨⟨Spec A,inferInstance,j,a,hg,Eventually.of_forall fun _ => rfl⟩,?_⟩
    rw [← hf w]
    exact hg'
  intro u hu hu'
  exact congrArg (· ≫ j) (he' u hu hu')

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
