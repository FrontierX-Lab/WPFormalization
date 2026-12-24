import Papers.WP.Proof.Spectral.Joint.MeasurableCorePeriod
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.NativeRadialTraceMeasurability
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Dirichlet
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Gram coefficients on the moving deck group and its original quotient measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Task2.CriticalMoving.Joint.TestPlane

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.SamplingCounting

def read (f : ℂ → ℂ) (p : SurfaceGroup × ℍ) :=
  ∫ a : PSL2, f ((a • p.2 : ℍ) : ℂ) ∂subgroupCounting p.1.val

theorem measurable_read (f : C(ℂ, ℂ)) : Measurable (read f) := by
  let K : Kernel (SurfaceGroup × ℍ) PSL2 :=
    subgroupCountingKernel.comap (Prod.fst : SurfaceGroup × ℍ → SurfaceGroup) measurable_fst
  have ha := (continuous_smul : Continuous (fun q : PSL2 × ℍ => q.1 • q.2)).measurable.comp
    (measurable_snd.prodMk (measurable_fst.snd :
      Measurable (fun p : (SurfaceGroup × ℍ) × PSL2 => p.1.2)))
  change Measurable (fun p : SurfaceGroup × ℍ => ∫ a, f ((a • p.2 : ℍ) : ℂ) ∂K p)
  exact ((f.continuous.measurable.comp (UpperHalfPlane.measurable_coe.comp ha)).stronglyMeasurable
    |>.integral_kernel_prod_right' (κ := K)).measurable

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group]
  {N M : ℕ}

theorem read_period (f : ℂ → ℂ) (hf : Bounded N f) (z : ℍ) :
    read f (Γ, z) = period l.group f (OrbitSurface.projection l.group z) := by
  let s : Set PSL2 := Γ.val.group
  let k : PSL2 → ℂ := fun a => f ((a • z : ℍ) : ℂ)
  let e : l.group ≃ s := l.equivalence.toEquiv
  have hAct (a : l.group) : (e a : PSL2) • z = (a : SL(2, ℝ)) • z := by
    change (l.equivalence a : PSL2) • z = _
    rw [← l.projects a, WP.V5.Local.Representation.mk_smul]
  have hs : MeasurableSet s := Γ.val.closedGroup.isClosed'.measurableSet
  have hFinite : (Function.support (s.indicator k)).Finite := by
    apply ((finite_bounded_deck_displacement l.group z (dist z UpperHalfPlane.I + N)).image
      (fun a => (e a : PSL2))).subset
    intro a ha
    have has : a ∈ s := by
      by_contra h
      exact ha (indicator_of_notMem h k)
    let b : l.group := e.symm ⟨a, has⟩
    have hb : (e b : PSL2) = a := congrArg Subtype.val (e.apply_symm_apply _)
    refine ⟨b, ?_, hb⟩
    change dist z ((b : SL(2, ℝ)) • z) ≤ dist z UpperHalfPlane.I + N
    rw [← hAct, hb]
    exact (dist_triangle _ _ _).trans (add_le_add le_rfl (hf _ (fun h =>
      ha ((indicator_of_mem has k).trans h))))
  have hi : IntegrableOn k s Measure.count := by
    rw [← integrable_indicator_iff hs, integrable_count_iff]
    exact summable_of_hasFiniteSupport (hFinite.subset (fun a ha h =>
      ha (show ‖s.indicator k a‖ = 0 by rw [h, norm_zero])))
  have hCount : s.Countable := Set.countable_coe_iff.mp (e.symm.injective.countable)
  change (∫ a in s, k a ∂Measure.count) = _
  rw [setIntegral_countable k hCount hi, period_projection, ← e.tsum_eq]
  apply tsum_congr
  intro a
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul, k, hAct]
  rfl

private def matrix (f g : C(ℂ, ℂ)) (G : SurfaceGroup) : ℂ :=
  ∫ z in dirichletDomain G, inner ℂ (read f (G, z)) (read g (G, z))

private theorem measurable_matrix (f g : C(ℂ, ℂ)) : Measurable (matrix f g) := by
  let D := {p : SurfaceGroup × ℍ | p.2 ∈ dirichletDomain p.1}
  let u (p : SurfaceGroup × ℍ) := inner ℂ (read f p) (read g p)
  have h : Measurable u := (measurable_read f).inner (𝕜 := ℂ) (measurable_read g)
  have h' : Measurable (fun G : SurfaceGroup => ∫ z : ℍ, (D.indicator u) (G, z)) :=
    (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℍ))
      (h.indicator WP.V5.Local.BallBorel.measurableSet_dirichletDomain_joint).stronglyMeasurable)
      |>.measurable
  convert h' using 1
  funext G
  unfold matrix
  rw [← integral_indicator (measurable_dirichletDomain G)]
  rfl

variable [IsCancelSMul l.group ℍ]

private theorem matrix_eq (f g : C(ℂ, ℂ)) (hf : Bounded N f) (hg : Bounded M g) :
    matrix f g Γ =
      inner ℂ ((memLp_period l.group f.continuous hf).toLp _)
        ((memLp_period l.group g.continuous hg).toLp _) := by
  let π := OrbitSurface.projection l.group
  let U (q : ActualPDE.Surface l.group) := inner ℂ (period l.group f q) (period l.group g q)
  have hu : Continuous U := (continuous_period l.group f.continuous hf).inner
    (continuous_period l.group g.continuous hg)
  have heq : (∫ z in OrbitSurface.fundamentalDomain l.group, U (π z)) =
      ∫ z in dirichletDomain Γ, U (π z) :=
    (OrbitSurface.isFundamentalDomain l.group).setIntegral_eq
      (WP.V5.Stage1.NativeQuotient.dirichletDomain_isFundamental Γ l) (by
        intro a z
        rw [show π (a • z) = π z from OrbitSurface.projection_smul l.group a z])
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ z in dirichletDomain Γ, U (π z) := by
      unfold matrix U π
      simp_rw [read_period Γ l f hf, read_period Γ l g hg]
    _ = ∫ q, U q ∂ActualPDE.surfaceArea l.group := by
      rw [← heq, ActualPDE.surfaceArea, OrbitSurface.area, OrbitSurface.areaFrom,
        integral_map (OrbitSurface.continuous_projection l.group).measurable.aemeasurable
          hu.aestronglyMeasurable]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [(memLp_period l.group f.continuous hf).coeFn_toLp,
        (memLp_period l.group g.continuous hg).coeFn_toLp] with q hq hq'
      rw [hq, hq']

theorem measurable_gram {Ω : Type*} [MeasurableSpace Ω] {group : Ω → SurfaceGroup}
    (h : Measurable group) (l : ∀ x, SL2Lift (Deck (group x)))
    [∀ x, DiscreteTopology (l x).group] [∀ x, IsCancelSMul (l x).group ℍ]
    (f g : C(ℂ, ℂ)) (hf : Bounded N f) (hg : Bounded M g) :
    Measurable (fun x => inner ℂ ((memLp_period (l x).group f.continuous hf).toLp _)
      ((memLp_period (l x).group g.continuous hg).toLp _)) :=
  by
    convert (measurable_matrix f g).comp h using 1
    funext x
    exact (matrix_eq (group x) (l x) f g hf hg).symm

end WP.V5.Task2.CriticalMoving.Joint.TestPlane
