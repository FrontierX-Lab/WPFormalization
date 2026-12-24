import Papers.WP.Proof.Spectral.Huang.WeakCarrierAxis
import Papers.WP.Proof.Spectral.Huang.WeakCarrierInterior
import Papers.WP.Proof.Spectral.Huang.WeakRepetitionBox
import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.CountBound
import Papers.WP.Proof.Local.BorderedSource.NativeFamily
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Repetitions on the original fibre are bounded in terms of one specified slot. -/

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.RecordsProof

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Local.BorderedSource
open WP.Critical.PrimitivePacking WP.V5.Stage1 MeasureTheory Real Finset

private theorem weak_repetitions_bound {f : ℝ → ℝ} {T B L x : ℝ}
    (hf : HuangTest f T B) (hL : 0 < L) (hx : 0 < x) (hle : x ≤ 2 * L) :
    |∑ ν ∈ Icc 1 ⌊T / L⌋₊, L * f ((ν : ℝ) * L) / sinh ((ν : ℝ) * L / 2)| ≤
      2 * B * repeatHarmonic T x := by
  have hB := hf.2.1
  have hT := hf.1
  have hpoint (ν : ℕ) (hν : ν ∈ Icc 1 ⌊T / L⌋₊) :
      |L * f ((ν : ℝ) * L) / sinh ((ν : ℝ) * L / 2)| ≤ 2 * B * (1 / (ν : ℝ)) := by
    have hν' : 0 < (ν : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hν).1
    have hd : 0 < sinh ((ν : ℝ) * L / 2) := Real.sinh_pos_iff.mpr (by positivity)
    rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    calc
      _ ≤ L * B := mul_le_mul_of_nonneg_left (hf.2.2.2.2.1 _) hL.le
      _ = 2 * B * (1 / (ν : ℝ)) * ((ν : ℝ) * L / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (self_le_sinh_iff.mpr (by positivity)) (by positivity)
  have ht : T / L ≤ 2 * T / x := by
    rw [div_le_div_iff₀ hL hx]
    nlinarith only [mul_le_mul_of_nonneg_left hle hT]
  unfold repeatHarmonic
  rw [Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hpoint).trans
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.floor_mono ht))
    (fun _ _ _ => by positivity)

private theorem weak_perimeter {h a k : ℕ} {x : Fin k → ℝ}
    (N : HuangBorderedSurface.{u, w} h a k x) (γ : N.model.curves.Primitive)
    (hγ : FullFilling N.model N.boundary γ) : ∑ i, x i ≤ 2 * N.model.curves.length γ := by
  have hPerimeter : boundaryLength N.boundary = ∑ i, x i := by
    calc
      _ = ∑ i, N.model.curves.length (N.boundary.curve (N.boundaryIndex i)) :=
        (Equiv.sum_comp N.boundaryIndex _).symm
      _ = _ := Finset.sum_congr rfl (fun i _ => N.length_eq i)
  rw [← hPerimeter]
  by_cases ho : (interior N.model.surface.domain).Nonempty
  · exact weak_interior_boundary_length N.model N.boundary ho γ hγ
  · exact weak_empty_boundary_length N.model N.boundary ho γ

private theorem weak_filling_bound {h a k : ℕ} {x : Fin k → ℝ}
    (S : HuangBorderedSurface.{u, w} h a k x) (hx : ∀ i, 0 < x i) (i : Fin k)
    {f : ℝ → ℝ} {T B : ℝ} (hf : HuangTest f T B) :
    |huangFillingOrbital S f T| ≤
      ((S.model.curves.short T).card : ℝ) * (2 * B * repeatHarmonic T (x i)) := by
  classical
  let C := (S.model.curves.short T).filter (FullFilling S.model S.boundary)
  unfold huangFillingOrbital
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _γ ∈ C, 2 * B * repeatHarmonic T (x i) := by
      apply sum_le_sum
      intro γ hγ
      have hi : x i ≤ ∑ j, x j := single_le_sum (fun j _ => (hx j).le) (mem_univ i)
      exact weak_repetitions_bound hf (S.model.curves.representative γ).period_pos (hx i)
        (hi.trans (weak_perimeter S γ (mem_filter.mp hγ).2))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hB := hf.2.1
      have hrep := repeatHarmonic_nonneg T (x i)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (M : HuangBorderedModuliFamily.{u, v, w} G)

theorem weak_repeated_fibre :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (h a k : ℕ) (hs : Stable h (a + k)) (x : Fin k → ℝ),
      (∀ i, 0 < x i) → ∀ (i : Fin k) (f : ℝ → ℝ) (T B : ℝ), HuangTest f T B →
        |huangCarrierFibre G M h a k hs x f T| ≤
          K * (carrierComplexity h a k : ℝ) * (1 + T) * exp T * B * repeatHarmonic T (x i) ∧
        (2 * T < ∑ i, x i → huangCarrierFibre G M h a k hs x f T = 0) := by
  classical
  obtain ⟨C, hC, hCountBound⟩ := OrbitalGaussian.primitiveCountBound_linear_exp
  let D := max 1 (4 * Real.pi * C)
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨2 * D, by linarith, ?_⟩
  intro h a k hs x hx i f T B hf
  let m := carrierComplexity h a k
  let L := carrierBoundaryLengths a x
  let S := M.realize h a k hs x hx
  let vol := wpVolume G h (a + k) L
  let D₀ := 2 * D * (m : ℝ) * (1 + T) * exp T * B
  let bound := D₀ * repeatHarmonic T (x i)
  have hrep := repeatHarmonic_nonneg T (x i)
  have hm : (1 : ℝ) ≤ (m : ℝ) := by
    have hs₁ := hs
    unfold Stable at hs₁
    exact_mod_cast (show 1 ≤ m by dsimp [m, carrierComplexity]; omega)
  have hT := hf.1
  have hB := hf.2.1
  have hBound : 0 ≤ bound := by
    have hD0 := zero_le_one.trans hD
    dsimp only [bound, D₀]
    positivity
  have hshort (N : HuangBorderedSurface.{u, w} h a k x) :
      ((N.model.curves.short T).card : ℝ) ≤ D * (m : ℝ) * exp T := by
    by_cases ho : (interior N.model.surface.domain).Nonempty
    · have hEuler : N.model.negativeEuler = m := by
        have hke : N.model.boundaries = k := by
          simpa only [Fintype.card_fin] using (Fintype.card_congr N.boundaryIndex).symm
        have hEq := N.model.euler_eq
        rw [N.genus_eq, N.cusps_eq, hke] at hEq
        unfold m carrierComplexity
        omega
      have hArea : 1 ≤ 4 * Real.pi * (m : ℝ) := by
        nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr hm) Real.pi_pos.le]
      have hN := weak_interior_short_card N.model N.boundary ho T
      rw [hEuler] at hN
      calc
        _ ≤ (primitiveCountBound (4 * Real.pi * (m : ℝ)) T : ℝ) := by exact_mod_cast hN
        _ ≤ C * (4 * Real.pi * (m : ℝ)) * exp T := hCountBound _ hArea T hT
        _ = (4 * Real.pi * C) * (m : ℝ) * exp T := by ring
        _ ≤ D * (m : ℝ) * exp T := by
          gcongr
          exact le_max_right _ _
    · have hN : ((N.model.curves.short T).card : ℝ) ≤ 1 := by
        exact_mod_cast weak_empty_short_card N.model ho T
      exact hN.trans (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hD hm) (Real.one_le_exp hT))
  have hPoint (X) : |huangFillingOrbital (S X) f T| ≤ bound := by
    apply (weak_filling_bound (S X) hx i hf).trans
    have hD0 := zero_le_one.trans hD
    calc
      _ ≤ D * (m : ℝ) * exp T * (2 * B * repeatHarmonic T (x i)) :=
        mul_le_mul_of_nonneg_right (hshort (S X)) (by positivity)
      _ = 2 * D * (m : ℝ) * 1 * exp T * B * repeatHarmonic T (x i) := by ring
      _ ≤ bound := by
        dsimp only [bound, D₀]
        gcongr
        linarith
  have hfibre : huangCarrierFibre G M h a k hs x f T =
      (∫ X, huangFillingOrbital (S X) f T ∂G.wpMeasure h (a + k) L) / vol := by
    simp only [huangCarrierFibre, dite_eq_left hx, L, S, vol]
  rw [hfibre]
  constructor
  · have hvol : 0 ≤ vol := ENNReal.toReal_nonneg
    rcases hvol.eq_or_lt with hv | hv
    · simpa only [← hv, div_zero, abs_zero] using hBound
    · have : IsFiniteMeasure (G.wpMeasure h (a + k) L) :=
        ⟨lt_top_iff_ne_top.mpr (G.finite_volume h (a + k) L hs
          (carrier_lengths_nonnegative a x hx))⟩
      rw [abs_div, abs_of_pos hv]
      apply (div_le_iff₀ hv).mpr
      simpa only [Real.norm_eq_abs, vol, wpVolume, measureReal_def] using
        (norm_integral_le_of_norm_le_const
          (μ := G.wpMeasure h (a + k) L) (C := bound)
          (f := fun X => huangFillingOrbital (S X) f T)
          (Filter.Eventually.of_forall (fun X => by simpa only [Real.norm_eq_abs] using hPoint X)))
  · intro hBad
    have hEach (X) : huangFillingOrbital (S X) f T = 0 := by
      unfold huangFillingOrbital
      apply Finset.sum_eq_zero
      intro γ hγ
      let N := S X
      have hγT : N.model.curves.length γ ≤ T :=
        ((S X).model.curves.mem_short T γ).mp (Finset.mem_filter.mp hγ).1
      have hlen := weak_perimeter N γ (Finset.mem_filter.mp hγ).2
      exact (not_lt_of_ge (hlen.trans (by linarith)) hBad).elim
    simp only [hEach, integral_zero, zero_div]

end WP.V5.Spectral.RecordsProof
