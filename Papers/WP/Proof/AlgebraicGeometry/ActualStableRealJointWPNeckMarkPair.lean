import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkBranch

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


theorem paired_lift [IsAffine S] (j : Z ⟶ W) [IsOpenImmersion j] (a : S ⟶ W)
    (x : Point S) (m : Point Z) (hm : m ≫ j = x ≫ a) :
    ∃ b : Point S → Point Z, PointLimit b (around x) m ∧
      ∀ᶠ y in around x, b y ≫ j = y ≫ a := by
  let t := pullback.lift m x hm
  obtain ⟨b,hb,he⟩ := (point_self x).open_lift (pullback.snd j a)
    (v := t) (pullback.lift_snd _ _ _)
  have hl := hb.comp (pullback.fst j a)
  rw [show t ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _] at hl
  refine ⟨_,hl,?_⟩
  filter_upwards [he] with y hy
  rw [Category.assoc,pullback.condition,← Category.assoc,hy]
  rfl

theorem marked_neighborhood [IsAffine S] [IsLocallyNoetherian S] (x : Point S)
    (t : Fin n) (a : S ⟶ F.prestable.curve) (ha : a ≫ p = 𝟙 _)
    (hx : x ≫ a = x ≫ F.prestable.marks t) :
    ∃ (r : ℝ) (L : Point S → ℂ), 0 < r ∧ Tendsto L (around x) (𝓝 0) ∧
      ∀ᶠ y in around x, ∃ b : ℂ → Point F.prestable.curve,
        (∀ w, b w ≫ p = y) ∧ Set.InjOn b (ball 0 r) ∧
        b 0 = y ≫ F.prestable.marks t ∧ b (L y) = y ≫ a ∧
        ∀ w ∈ ball 0 r, Brody.Plot b w ∧
          ∀ i, b w = y ≫ F.prestable.marks i → i = t := by
  have hs : (x ≫ F.prestable.marks t) o ∈ (p).smoothLocus := mark_regular F t _
  obtain ⟨A,R,j,m,N,v,hj,hN,hv,hm,he,-⟩ := line_open F _ hs
  obtain ⟨b,hb,hb'⟩ := paired_lift j (F.prestable.marks t) x m hm
  obtain ⟨c,hc,hc'⟩ := paired_lift j a x m (hm.trans hx.symm)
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
  have hl : Tendsto L (around x) (𝓝 0) := by
    have h := (value_tendsto (hc.comp N) (MvPolynomial.X 0)).sub
      (value_tendsto (hb.comp N) (MvPolynomial.X 0))
    rwa [sub_self] at h
  refine ⟨r,L,hr,hl,?_⟩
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
