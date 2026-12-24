import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalReducedSandwich
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.UniformChartResolventMajorant

/-! The compact physical chart trace of the original normalized reduced
resolvent has its jointly controlled Fourier realization. -/

noncomputable section
set_option autoImplicit false

open Set Filter InnerProductSpace MeasureTheory UnitAddTorus
open scoped MatrixGroups UpperHalfPlane NNReal Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.ModelZeta

local instance localizedReducedTraceHaarMeasure : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

private abbrev SquareL2 := Lp ℂ 2 (Measure.pi fun _ : Fin 2 => AddCircle.haarAddCircle (T := 1))

/-- The compact chart trace is operator holomorphic even at the genuine
small spectral pole, since its fixed reference factors are square summable. -/
theorem actual_normal_reduced_chart_trace_analyticOnNhd
    (F : NormalSourceFamily) (s : ℝ≥0) (U : normalSourceHilbert F s →L[ℂ] SquareL2)
    (hHS : Summable (fun j : Fin 2 → ℤ => ‖normalSourceReferenceInverse F s
      (U.adjoint ((mFourierBasis (d := Fin 2)) j))‖ ^ 2)) :
    AnalyticOnNhd ℂ (fun z => ∑' j : Fin 2 → ℤ,
      inner ℂ ((mFourierBasis (d := Fin 2)) j)
        (U ((normalSourceReducedResolvent F s z - normalSourceReferenceInverse F s)
          (U.adjoint ((mFourierBasis (d := Fin 2)) j))))) (rightHalfPlane (1 / 2)) := by
  let S := normalSourceReferenceInverse F s
  let Q := normalSourceReducedResolvent F s
  let M := normalSourceReducedMiddle F s
  have hS := (normalSourceReferenceInverse_spec F s).1
  have hQ := (normalSourceReducedResolvent_spec F s).2.2.2.1
  apply reduced_rectangular_trace_analyticOnNhd _ (mFourierBasis (d := Fin 2)) Q S U M
    hQ hS.adjoint_eq (normal_source_reduced_fixed_inverse_sandwich F s) _ hHS
  intro z hz
  let δ (y : ℂ) := y * (1-y) + 1
  have hD : ContinuousAt δ z := by unfold δ; fun_prop
  have hM : ContinuousAt M z :=
    ((hD.smul continuousAt_const).add ((hD.pow 2).smul (hQ z hz).continuousAt)).sub
      ((continuousAt_const.add hD).smul continuousAt_const)
  let C := ‖M z‖ + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hV : {y | y ∈ rightHalfPlane (1 / 2) ∧ ‖M y‖ < C} ∈ 𝓝 z :=
    inter_mem ((rightHalfPlane_isOpen _).mem_nhds hz)
      (hM.norm.eventually (Iio_mem_nhds (lt_add_one _)))
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp hV
  exact ⟨C,hC,r,hr,fun y hy => (hR hy).1,fun y hy => (hR hy).2.le⟩

/-- The fixed actual cutoff graph Fourier bound and the common scalar
diagonal coefficients give the compact trace's joint continuity. -/
theorem actual_normal_reduced_chart_trace_continuousOn
    (F : NormalSourceFamily) {T : Type*} [TopologicalSpace T] (waist : T → ℝ≥0)
    (z : T → ℂ) (D : Set T)
    (U : ∀ t, normalSourceHilbert F (waist t) →L[ℂ] SquareL2)
    (hSpectral : ∀ t ∈ D, z t ∈ rightHalfPlane (1 / 2))
    (B C : ℝ) (hC : 0 ≤ C)
    (hM : ∀ t ∈ D, ‖normalSourceReducedMiddle F (waist t) (z t)‖ ≤ C)
    (hFactor : ∀ t, ∃ V : normalSourceHilbert F (waist t) →L[ℂ] SquareL2, ‖V‖ ≤ B ∧
      (U t).comp (normalSourceReferenceInverse F (waist t)) = compactChartFourierSmoothing.comp V)
    (hDiag : ∀ j : Fin 2 → ℤ, ContinuousOn (fun t =>
      inner ℂ ((mFourierBasis (d := Fin 2)) j)
        (U t ((normalSourceReducedResolvent F (waist t) (z t) -
          normalSourceReferenceInverse F (waist t))
          ((U t).adjoint ((mFourierBasis (d := Fin 2)) j))))) D) :
    ContinuousOn (fun t => ∑' j : Fin 2 → ℤ,
      inner ℂ ((mFourierBasis (d := Fin 2)) j)
        (U t ((normalSourceReducedResolvent F (waist t) (z t) -
          normalSourceReferenceInverse F (waist t))
          ((U t).adjoint ((mFourierBasis (d := Fin 2)) j))))) D := by
  let S (t : T) := normalSourceReferenceInverse F (waist t)
  let Q (t : T) := normalSourceReducedResolvent F (waist t) (z t)
  let M (t : T) := normalSourceReducedMiddle F (waist t) (z t)
  have hS (t : T) : (S t).adjoint = S t :=
    (normalSourceReferenceInverse_spec F (waist t)).1.adjoint_eq
  obtain ⟨b,hb,hLoc⟩ := affine_chart_resolvent_shared_diagonal_bound S U B hS hFactor
  exact varying_reduced_rectangular_trace_continuousOn D (mFourierBasis (d := Fin 2))
    Q S M U C hC hM (fun t _ => hS t)
    (fun t ht => normal_source_reduced_fixed_inverse_sandwich F (waist t) (z t) (hSpectral t ht))
    hDiag b hb (fun j t _ => hLoc j t)

end WP.V5.Spectral.SchulzeExact
