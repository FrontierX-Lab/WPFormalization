import Papers.WP.Proof.Geometry.ActualWeakGradient.C1WeakGradient
import Mathlib.MeasureTheory.Function.L2Space

/-! Strong convergence on compact subsets passes the original weak-gradient
formulas to the limit, without a global finite-measure assumption. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace WP.V5.Spectral.OriginalWeakForm

open WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- Strong `L²` convergence on all compact subsets of the original open plane set. -/
def LocalL2Tendsto (O : Set Plane) (F : ℕ → Plane → ℂ) (f : Plane → ℂ) : Prop :=
  ∀ K : Set Plane, IsCompact K → K ⊆ O →
    ∃ hF : ∀ n, MemLp (F n) 2 (volume.restrict K),
    ∃ hf : MemLp f 2 (volume.restrict K),
      Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f))

namespace LocalL2Tendsto

theorem locallyIntegrable {O : Set Plane} {F : ℕ → Plane → ℂ} {f : Plane → ℂ}
    (hO : IsOpen O) (h : LocalL2Tendsto O F f) : LocallyIntegrableOn f O volume := by
  refine (locallyIntegrableOn_iff hO.isLocallyClosed).mpr (fun K hKO hK => ?_)
  let _ : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  obtain ⟨_, hf, _⟩ := h K hK hKO
  exact hf.integrable (by norm_num)

private theorem inner_toLp_conj_eq {μ : Measure Plane} (f g : Plane → ℂ)
    (hf : MemLp f 2 μ) (hg : MemLp (fun z => star (g z)) 2 μ) :
    inner ℂ (hg.toLp (fun z => star (g z))) (hf.toLp f) = ∫ z, f z * g z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy, RCLike.inner_apply]
  simp

/-- A fixed continuous compactly supported test is a continuous functional
on the local `L²` space containing its support. -/
theorem integral_mul_tendsto {O : Set Plane} {F : ℕ → Plane → ℂ} {f : Plane → ℂ}
    (hO : IsOpen O) (h : LocalL2Tendsto O F f) (g : Plane → ℂ) (hg : Continuous g)
    (hgC : HasCompactSupport g) (hS : tsupport g ⊆ O) :
    Tendsto (fun n => ∫ z in O, F n z * g z) atTop (𝓝 (∫ z in O, f z * g z)) := by
  let K := tsupport g
  let μ := (volume : Measure Plane).restrict K
  obtain ⟨hF, hf, hL⟩ := h K hgC hS
  have hgL : MemLp (fun z => star (g z)) 2 μ :=
    (continuous_star.comp hg).memLp_of_hasCompactSupport (hgC.comp_left (star_zero ℂ))
  let test := hgL.toLp (fun z => star (g z))
  have hTest (u : Plane → ℂ) (hu : MemLp u 2 μ) : inner ℂ test (hu.toLp u) = ∫ z in O, u z * g z := by
    trans ∫ z in K, u z * g z
    · exact inner_toLp_conj_eq u g hu hgL
    · symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hO.measurableSet hS
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport hx.2, mul_zero]
  have hLim := ((innerSL ℂ test).continuous.tendsto (hf.toLp f)).comp hL
  simpa only [Function.comp_def, innerSL_apply_apply, hTest] using hLim

end LocalL2Tendsto

private theorem real_test_as_complex_support (g : Plane → ℝ) :
    tsupport (fun z => (g z : ℂ)) ⊆ tsupport g := by
  apply closure_minimal _ (isClosed_tsupport g)
  intro z hz
  by_contra hn
  have h := image_eq_zero_of_notMem_tsupport hn
  exact hz (by simp [h])

/-- A strong local `L²` limit with the two strong local derivative limits
satisfies the original weak-gradient predicate on the entire open set. -/
theorem weakGradientOn_of_localL2Tendsto (O : Set Plane) (hO : IsOpen O)
    (F X Y : ℕ → Plane → ℂ) (f gx gy : Plane → ℂ)
    (hF : LocalL2Tendsto O F f) (hX : LocalL2Tendsto O X gx) (hY : LocalL2Tendsto O Y gy)
    (hGrad : ∀ n, WeakGradientOn O (F n) (X n) (Y n)) : WeakGradientOn O f gx gy := by
  refine ⟨hF.locallyIntegrable hO, hX.locallyIntegrable hO, hY.locallyIntegrable hO, ?_⟩
  intro φ hφ hφC hS
  have hDeriv (v : Plane) :
      Tendsto (fun n => ∫ z in O, F n z * (fderiv ℝ φ z v : ℂ)) atTop
        (𝓝 (∫ z in O, f z * (fderiv ℝ φ z v : ℂ))) := by
    let d := fun z => fderiv ℝ φ z v
    have hd : Continuous d := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdS : tsupport d ⊆ O := (tsupport_fderiv_apply_subset ℝ v).trans hS
    exact hF.integral_mul_tendsto hO _ (Complex.continuous_ofReal.comp hd)
      ((hφC.fderiv_apply ℝ v).comp_left Complex.ofReal_zero)
      ((real_test_as_complex_support d).trans hdS)
  have hC : HasCompactSupport (fun z => (φ z : ℂ)) := hφC.comp_left Complex.ofReal_zero
  have hC' : Continuous (fun z => (φ z : ℂ)) := Complex.continuous_ofReal.comp hφ.continuous
  have hS' : tsupport (fun z => (φ z : ℂ)) ⊆ O := (real_test_as_complex_support φ).trans hS
  have hEq₁ (n : ℕ) := ((hGrad n).2.2.2 φ hφ hφC hS).1
  have hEq₂ (n : ℕ) := ((hGrad n).2.2.2 φ hφ hφC hS).2
  have hDX := hDeriv (1, 0)
  have hDY := hDeriv (0, 1)
  have hIX := (hX.integral_mul_tendsto hO _ hC' hC hS').neg
  have hIY := (hY.integral_mul_tendsto hO _ hC' hC hS').neg
  simp only [testX, testY] at hEq₁ hEq₂ ⊢
  exact ⟨tendsto_nhds_unique (hDX.congr (fun n => hEq₁ n)) hIX,
    tendsto_nhds_unique (hDY.congr (fun n => hEq₂ n)) hIY⟩

end WP.V5.Spectral.OriginalWeakForm
