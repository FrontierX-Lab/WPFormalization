import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteSnakeLabelKernel

/-! The original finite-snake kernel can be conditioned on a measurable
real-time lifetime path, with the Gaussian formula on the Borel set of
nonnegative Hölder lifetimes. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WP.V5.Brownian.TangentCoding

private def finiteSnakeHolderLifetimeSet (T : ℝ) : Set C(ℝ, ℝ) :=
  {e | (∀ t ∈ Icc 0 T, 0 ≤ e t) ∧ ∃ K : ℝ≥0, HolderOnWith K (1 / 8) e (Icc 0 T)}

private theorem isClosed_fixedHolderLifetime (T : ℝ) (K : ℝ≥0) :
    IsClosed {e : C(ℝ, ℝ) | HolderOnWith K (1 / 8) e (Icc 0 T)} := by
  have hSet : {e : C(ℝ, ℝ) | HolderOnWith K (1 / 8) e (Icc 0 T)} =
      ⋂ s : Icc 0 T, ⋂ t : Icc 0 T,
        {e : C(ℝ, ℝ) | edist (e s) (e t) ≤ K * edist (s : ℝ) t ^ ((1 / 8 : ℝ≥0) : ℝ)} := by
    ext e
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h s t => h s s.property t t.property, fun h s hs t ht => h ⟨s, hs⟩ ⟨t, ht⟩⟩
  rw [hSet]
  exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_le (by fun_prop) continuous_const

private theorem measurableSet_finiteSnakeHolderLifetimeSet (T : ℝ) :
    MeasurableSet (finiteSnakeHolderLifetimeSet T) := by
  have hNonnegative : IsClosed {e : C(ℝ, ℝ) | ∀ t ∈ Icc 0 T, 0 ≤ e t} := by
    have hSet : {e : C(ℝ, ℝ) | ∀ t ∈ Icc 0 T, 0 ≤ e t} =
        ⋂ t : Icc 0 T, {e : C(ℝ, ℝ) | 0 ≤ e t} := by
      ext e
      simp only [mem_iInter, mem_ofPred_eq, Subtype.forall]
    rw [hSet]
    exact isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
  have hHolder : {e : C(ℝ, ℝ) | ∃ K : ℝ≥0, HolderOnWith K (1 / 8) e (Icc 0 T)} =
      ⋃ n : ℕ, {e : C(ℝ, ℝ) | HolderOnWith (n : ℝ≥0) (1 / 8) e (Icc 0 T)} := by
    ext e
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨K, hK⟩
      obtain ⟨n, hn⟩ := exists_nat_ge K
      exact ⟨n, hK.mono_const hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, hn⟩
  have hMeasurable : MeasurableSet {e : C(ℝ, ℝ) | ∃ K : ℝ≥0, HolderOnWith K (1 / 8) e (Icc 0 T)} := by
    rw [hHolder]
    exact MeasurableSet.iUnion fun n => (isClosed_fixedHolderLifetime T n).measurableSet
  exact hNonnegative.measurableSet.inter hMeasurable

/-- The domain on which the original conditional label kernel is evaluated. -/
theorem measurableSet_validFiniteSnakeLifetime (T : ℝ) :
    MeasurableSet {e : C(ℝ, ℝ) | (∀ t ∈ Icc 0 T, 0 ≤ e t) ∧
      ∃ K : ℝ≥0, HolderOnWith K (1 / 8) e (Icc 0 T)} :=
  measurableSet_finiteSnakeHolderLifetimeSet T

private def selectFiniteSnakeLifetime (T : ℝ) (e : C(ℝ, ℝ)) : FiniteSnakeHolderLifetime T := by
  classical
  exact if he : e ∈ finiteSnakeHolderLifetimeSet T then ⟨e, he⟩ else
    ⟨0, fun _ _ => le_rfl, ⟨0, by simp [HolderOnWith]⟩⟩

private theorem measurable_selectFiniteSnakeLifetime (T : ℝ) : Measurable (selectFiniteSnakeLifetime T) := by
  classical
  have hEq : (fun e => (selectFiniteSnakeLifetime T e).val) =
      (finiteSnakeHolderLifetimeSet T).piecewise id (fun _ => 0) := by
    funext e
    by_cases he : e ∈ finiteSnakeHolderLifetimeSet T <;> simp [selectFiniteSnakeLifetime, piecewise, he]
  have hMeas : Measurable (fun e => (selectFiniteSnakeLifetime T e).val) := by
    rw [hEq]
    exact measurable_id.piecewise (measurableSet_finiteSnakeHolderLifetimeSet T) measurable_const
  exact hMeas.subtype_mk

/-- The original conditional Gaussian finite-snake law on all measurable
lifetime parameters, with the zero lifetime used outside the valid set. -/
def finiteSnakeLabelKernelOnPaths {T : ℝ} (hT : 0 ≤ T) : Kernel C(ℝ, ℝ) C(ℝ, ℝ) :=
  (finiteSnakeRealLabelKernel hT).comap (selectFiniteSnakeLifetime T) (measurable_selectFiniteSnakeLifetime T)

instance finiteSnakeLabelKernelOnPaths_isMarkov {T : ℝ} (hT : 0 ≤ T) :
    IsMarkovKernel (finiteSnakeLabelKernelOnPaths hT) :=
  Kernel.IsMarkovKernel.comap _ (measurable_selectFiniteSnakeLifetime T)

/-- At a valid lifetime the total kernel is the original continuous label law. -/
theorem finiteSnakeLabelKernelOnPaths_apply_of_valid {T : ℝ} (hT : 0 ≤ T)
    (e : FiniteSnakeHolderLifetime T) :
    finiteSnakeLabelKernelOnPaths hT e.val = finiteSnakeRealLabelKernel hT e := by
  have hGood : e.val ∈ finiteSnakeHolderLifetimeSet T := e.property
  have hSelect : selectFiniteSnakeLifetime T e.val = e := by
    unfold selectFiniteSnakeLifetime
    exact dite_eq_left hGood
  rw [finiteSnakeLabelKernelOnPaths, Kernel.comap_apply, hSelect]

/-- All moments in the finite-side tangent-coupling input follow at the
actual lifetime whenever it is a nonnegative Hölder path. -/
theorem finiteSnakeLabelKernelOnPaths_moments {T : ℝ} (hT : 0 ≤ T) (e : C(ℝ, ℝ))
    (hNonnegative : ∀ t ∈ Icc 0 T, 0 ≤ e t)
    (hHolder : ∃ K : ℝ≥0, HolderOnWith K (1 / 8) e (Icc 0 T)) :
    IsGaussianProcess (fun (t : Icc 0 T) (z : C(ℝ, ℝ)) ↦ z t) (finiteSnakeLabelKernelOnPaths hT e) ∧
    (∀ t ∈ Icc 0 T, (∫ z, z t ∂(finiteSnakeLabelKernelOnPaths hT e)) = 0) ∧
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      cov[fun z ↦ z s, fun z ↦ z t; finiteSnakeLabelKernelOnPaths hT e] = finiteLifetimeCovariance e s t := by
  rw [finiteSnakeLabelKernelOnPaths_apply_of_valid hT ⟨e, hNonnegative, hHolder⟩]
  exact finiteSnakeRealLabelKernel_moments hT ⟨e, hNonnegative, hHolder⟩

end WP.V5.Brownian.TangentCoding
