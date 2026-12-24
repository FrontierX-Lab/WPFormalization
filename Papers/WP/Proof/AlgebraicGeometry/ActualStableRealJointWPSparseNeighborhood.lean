import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSparseBranch

/-! Each nearby fibre contains an unmarked closed coordinate disk covering a fixed neighborhood. -/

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

theorem ordinary_neighborhood [IsAffine S] [IsLocallyNoetherian S] (x : Point F.prestable.curve)
    [IsClosedImmersion (x ≫ p)] (hs : x o ∈ (p).smoothLocus)
    (ho : ∀ i, x ≠ (x ≫ p) ≫ F.prestable.marks i) :
    ∃ (A : CommRingCat.{0}) (j : Spec A ⟶ F.prestable.curve) (_ : IsOpenImmersion j)
      (m : Point (Spec A)), m ≫ j = x ∧ ∃ V ∈ around m,
      ∀ᶠ s in around (x ≫ p), ∃ (d : ℝ) (a : ℂ → Point F.prestable.curve),
      0 < d ∧ (∀ w, a w ≫ p = s) ∧ Set.InjOn a (closedBall (0 : ℂ) d) ∧
      (∀ w ∈ closedBall (0 : ℂ) d,
        Brody.Plot a w ∧ ∀ i, a w ≠ s ≫ F.prestable.marks i) ∧
      ∀ u ∈ V, u ≫ j ≫ p = s → u ≫ j ∈ a '' closedBall (0 : ℂ) d := by
  obtain ⟨A,R,j,m,N,v,hj,hN,hv,hm,he,_⟩ := line_open F x hs
  have h : m ≫ j ≫ p = x ≫ p := by rw [← Category.assoc,hm]
  let _ : IsClosedImmersion (m ≫ j ≫ p) := h.symm ▸ inferInstanceAs (IsClosedImmersion (x ≫ p))
  have ha := avoid_section F j m (by rw [h,hm]; exact ho)
  obtain ⟨V,hV,hb⟩ := ordinary_branch (j ≫ p) N v he m _ ha
  refine ⟨A,j,hj,m,hm,V,hV,?_⟩
  rw [h] at hb
  filter_upwards [hb] with s hs'
  obtain ⟨d,a,hd,hf,hi,ho',he'⟩ := hs'
  refine ⟨d,fun z => a z ≫ j,hd,fun z => (Category.assoc _ _ _).trans (hf z),?_,?_,?_⟩
  · exact fun _ hx _ hy eq => hi hx hy ((cancel_mono j).mp eq)
  · intro w hw
    obtain ⟨hg,hg'⟩ := ho' _ hw
    refine ⟨⟨Spec A,inferInstance,j,a,hg,Eventually.of_forall fun _ => rfl⟩,?_⟩
    rw [← hf w]
    exact hg'
  intro u hu hu'
  obtain ⟨w,hw,rfl⟩ := he' u hu hu'
  exact ⟨w,hw,rfl⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
