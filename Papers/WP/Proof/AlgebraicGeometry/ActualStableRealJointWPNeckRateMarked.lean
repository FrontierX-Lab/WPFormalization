import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRateAnalytic

/-! Two sections meeting at a retained point lie in a uniform relative disk. -/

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


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem marked_rate [IsAffine S] [IsLocallyNoetherian S]
    {s : E → Point S} {w : E} (ht : AnalyticPoints s w)
    (t : Fin n) (a : S ⟶ F.prestable.curve) (ha : a ≫ p = 𝟙 _)
    (hx : s w ≫ a = s w ≫ F.prestable.marks t) :
    ∃ (r : ℝ) (L : Point S → ℂ), 0 < r ∧ AnalyticAt ℂ (L ∘ s) w ∧ Tendsto L (around (s w)) (𝓝 0) ∧
      ∀ᶠ y in around (s w), ∃ b : ℂ → Point F.prestable.curve,
        (∀ w, b w ≫ p = y) ∧ Set.InjOn b (ball 0 r) ∧
        b 0 = y ≫ F.prestable.marks t ∧ b (L y) = y ≫ a ∧
        ∀ w ∈ ball 0 r, Brody.Plot b w ∧
          ∀ i, b w = y ≫ F.prestable.marks i → i = t := by
  have hs : (s w ≫ F.prestable.marks t) o ∈ (p).smoothLocus := mark_regular F t _
  obtain ⟨A,R,j,m,N,v,hj,hN,hv,hm,he,-⟩ := line_open F _ hs
  obtain ⟨b,hb,hb'⟩ := paired_lift j (F.prestable.marks t) (s w) m hm
  obtain ⟨c,hc,hc'⟩ := paired_lift j a (s w) m (hm.trans hx.symm)
  have hU : ∀ᶠ u in around m, ∀ i, u ≫ j = (u ≫ j ≫ p) ≫ F.prestable.marks i → i = t := by
    rw [eventually_all]
    intro i
    by_cases hit : i = t
    · exact Eventually.of_forall fun _ _ => hit
    have h : j (m o) ∉ Set.range (F.prestable.marks i) := by
      rw [← Scheme.Hom.comp_apply,hm]
      exact Set.disjoint_left.mp (F.prestable.disjoint (Ne.symm hit)) (Set.mem_range_self _)
    exact (avoid_mark F j m i h).mono fun _ h₀ h₁ => (h₀ h₁).elim
  obtain ⟨r,hr,H⟩ := through_pair (j ≫ p) N v he m _ hU
  let L (y : Point S) := coordinate (c y ≫ N) - coordinate (b y ≫ N)
  have hl : Tendsto L (around (s w)) (𝓝 0) := by
    have h := (value_tendsto (hc.comp N) (MvPolynomial.X 0)).sub
      (value_tendsto (hb.comp N) (MvPolynomial.X 0))
    rwa [sub_self] at h
  have hb₀ := paired_analytic j (F.prestable.marks t) ht m hm hb'
  have hc₀ := paired_analytic j a ht m (hm.trans hx.symm) hc'
  have hA : AnalyticAt ℂ (L ∘ s) w :=
    (analytic_value_at (hc₀.comp N) (MvPolynomial.X 0)).sub
      (analytic_value_at (hb₀.comp N) (MvPolynomial.X 0))
  refine ⟨r,L,hr,hA,hl,?_⟩
  have ht := (tendsto_around.mpr hb).prodMk (tendsto_around.mpr hc)
  filter_upwards [hb',hc',ht.eventually H] with y hy hy' h
  have h₀ : b y ≫ j ≫ p = y := by
    rw [← Category.assoc,hy,Category.assoc,F.prestable.section_eq,Category.comp_id]
  have h₁ : c y ≫ j ≫ p = y := by
    rw [← Category.assoc,hy',Category.assoc,ha,Category.comp_id]
  obtain ⟨u,hu,hi,hb₀,hb₁,hd⟩ := h (h₀.trans h₁.symm)
  have hu' (w) : u w ≫ j ≫ p = y := (hu w).trans h₀
  refine ⟨fun w => u w ≫ j,fun w => (Category.assoc _ _ _).trans (hu' w),
    fun _ h₁ _ h₂ h₃ => hi h₁ h₂ ((cancel_mono j).mp h₃),?_,?_,?_⟩
  · exact (congrArg (· ≫ j) hb₀).trans hy
  · exact (congrArg (· ≫ j) hb₁).trans hy'
  intro w hw
  obtain ⟨hp,hq⟩ := hd w hw
  refine ⟨⟨Spec A,inferInstance,j,u,hp,Eventually.of_forall fun _ => rfl⟩,?_⟩
  rwa [← hu' w]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
