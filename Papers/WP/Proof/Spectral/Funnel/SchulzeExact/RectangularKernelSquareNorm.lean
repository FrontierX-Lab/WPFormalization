import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! The exact square-integrable rectangular model kernels give the
Hilbert–Schmidt row norm by original-area Fubini and Parseval. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory InnerProductSpace
open scoped ENNReal lp

namespace WP.V5.Spectral.SchulzeExact

private theorem lp_two_norm_square_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℂ 2 μ) : (∫ x, ‖f x‖^2 ∂μ) = ‖f‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) f,L2.inner_def]
  change (∫ x, ‖f x‖^2 ∂μ) = RCLike.re (∫ x, inner ℂ (f x) (f x) ∂μ)
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (ae_of_all _ (fun x => (inner_self_eq_norm_sq (𝕜 := ℂ) (f x)).symm))

private theorem memLp_norm_square_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℂ) (hf : MemLp f 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ) = ENNReal.ofReal (‖hf.toLp f‖^2) := by
  have hI := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun _ => sq_nonneg _))]
  congr 1
  rw [← lp_two_norm_square_integral (hf.toLp f)]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- Parseval for each genuine fixed observation and Fubini in its original
product measure identify the squared Hilbert–Schmidt sum with the square
integral of its actual kernel. -/
theorem rectangular_original_kernel_square_norm {X Y I : Type*} [Countable I]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [SigmaFinite μ] [SigmaFinite ν] (e : HilbertBasis I ℂ (Lp ℂ 2 ν))
    (K : X × Y → ℂ) (hK : MemLp K 2 (μ.prod ν))
    (hRows : ∀ x, MemLp (fun y => star (K (x,y))) 2 ν)
    (A : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ)
    (hRead : ∀ f : Lp ℂ 2 ν, A f =ᵐ[μ] fun x => ∫ y, K (x,y) * f y ∂ν) :
    Summable (fun i => ‖A (e i)‖^2) ∧
      ∑' i, ‖A (e i)‖^2 = ∫ z, ‖K z‖^2 ∂(μ.prod ν) := by
  let u (x : X) : Lp ℂ 2 ν := (hRows x).toLp (fun y => star (K (x,y)))
  have hRead' (f : Lp ℂ 2 ν) : A f =ᵐ[μ] fun x => inner ℂ (u x) f := by
    refine (hRead f).trans (ae_of_all _ ?_)
    intro x
    change (∫ y, K (x,y) * f y ∂ν) = inner ℂ (u x) f
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hRows x).coeFn_toLp] with y hy
    rw [RCLike.inner_apply]
    change K (x,y) * f y = f y * star (u x y)
    rw [show u x y = star (K (x,y)) from hy,star_star,mul_comm]
  have hAll : ∀ᵐ x ∂μ, ∀ i, A (e i) x = inner ℂ (u x) (e i) :=
    ae_all_iff.mpr (fun i => hRead' (e i))
  have hParseval (x : X) :
      (∑' i, ENNReal.ofReal (‖inner ℂ (u x) (e i)‖^2)) = ENNReal.ofReal (‖u x‖^2) := by
    have h := lp.hasSum_norm (p := 2) (by norm_num) (e.repr (u x))
    have h' : HasSum (fun i => ‖inner ℂ (u x) (e i)‖^2) (‖u x‖^2) := by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two,e.repr_apply_apply,
        LinearIsometryEquiv.norm_map,norm_inner_symm (u x)] using h
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h'.summable,h'.tsum_eq]
  let J (i : I) (x : X) := ENNReal.ofReal (‖A (e i) x‖^2)
  have hJ (i : I) : AEMeasurable (J i) μ :=
    ((Lp.aestronglyMeasurable (A (e i))).norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hKMeas : AEMeasurable (fun z => ENNReal.ofReal (‖K z‖^2)) (μ.prod ν) :=
    (hK.aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hKInt := (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).mp hK
  have hInt : (∫⁻ z, ENNReal.ofReal (‖K z‖^2) ∂μ.prod ν) =
      ENNReal.ofReal (∫ z, ‖K z‖^2 ∂μ.prod ν) :=
    (ofReal_integral_eq_lintegral_ofReal hKInt (ae_of_all _ fun _ => sq_nonneg _)).symm
  have hMain : (∑' i, ENNReal.ofReal (‖A (e i)‖^2)) =
      ENNReal.ofReal (∫ z, ‖K z‖^2 ∂μ.prod ν) := by
    calc
      _ = ∑' i, ∫⁻ x, J i x ∂μ := tsum_congr fun i => by
        have h := memLp_norm_square_lintegral (A (e i) : X → ℂ) (Lp.memLp (A (e i)))
        rw [Lp.toLp_coeFn] at h
        exact h.symm
      _ = ∫⁻ x, ∑' i, J i x ∂μ := (lintegral_tsum hJ).symm
      _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖K (x,y)‖^2) ∂ν ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hAll] with x hx
        calc
          _ = ∑' i, ENNReal.ofReal (‖inner ℂ (u x) (e i)‖^2) := tsum_congr fun i => by
            change ENNReal.ofReal (‖A (e i) x‖^2) = _
            rw [hx i]
          _ = ENNReal.ofReal (‖u x‖^2) := hParseval x
          _ = _ := by
            rw [← memLp_norm_square_lintegral _ (hRows x)]
            simp only [norm_star]
      _ = ∫⁻ z, ENNReal.ofReal (‖K z‖^2) ∂μ.prod ν := (lintegral_prod _ hKMeas).symm
      _ = _ := hInt
  have hFin : (∑' i, ENNReal.ofReal (‖A (e i)‖^2)) ≠ ⊤ := hMain.trans_ne ENNReal.ofReal_ne_top
  have hS : Summable (fun i => ‖A (e i)‖^2) := by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hFin
  refine ⟨hS,?_⟩
  have hReal := congrArg ENNReal.toReal hMain
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hS,ENNReal.toReal_ofReal
    (tsum_nonneg fun _ => sq_nonneg _),ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] at hReal
  exact hReal

end WP.V5.Spectral.SchulzeExact
