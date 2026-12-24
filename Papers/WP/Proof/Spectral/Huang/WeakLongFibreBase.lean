import Papers.WP.Proof.Spectral.Huang.WeakCarrierAxis
import Papers.WP.Proof.Spectral.Huang.LongFillingBound
import Papers.WP.Proof.Spectral.Huang.Nonsimple.FibreBasics
import Papers.WP.Proof.Spectral.Huang.Nonsimple.EdgeIntegrable
import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.CountBound
import Papers.WP.Proof.Local.BorderedSource.NativeFamily

/-! The cutoff statistic on the given normalized fibres. A line with no interior
has only one primitive. Its powers are controlled by the length cutoff itself. -/

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.RecordsProof

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Local.BorderedSource
open WP.Critical.PrimitivePacking WP.V5.Stage1 MeasureTheory Real
open scoped _root_.Classical

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (M : HuangBorderedModuliFamily.{u, v, w} G)

/-- Apply the interior estimates only where the actual cover has interior.
The bound and perimeter support use all fibres of the given moduli family. -/
theorem weak_long_fibre_of_interior
    (hCount : ∀ (N : BorderedGeometry.{u, w}) (_ : BoundaryRealization N),
      (interior N.surface.domain).Nonempty → ∀ T : ℝ, (N.curves.short T).card ≤
        primitiveCountBound (4 * Real.pi * (N.negativeEuler : ℝ)) T)
    (hBoundary : ∀ (N : BorderedGeometry.{u, w}) (R : BoundaryRealization N),
      (interior N.surface.domain).Nonempty → ∀ γ : N.curves.Primitive,
        FullFilling N R γ → boundaryLength R ≤ 2 * N.curves.length γ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (h a k : ℕ) (hs : Stable h (a + k)) (x : Fin k → ℝ),
      (∀ i, 0 < x i) → ∀ (f : ℝ → ℝ) (T B : ℝ), HuangTest f T B →
        |huangCarrierFibre G M h a k hs x (longPart f) T| ≤
          K * (carrierComplexity h a k : ℝ) * (1 + T) * exp T * B ∧
        (2 * T < ∑ i, x i → huangCarrierFibre G M h a k hs x (longPart f) T = 0) := by
  obtain ⟨C, hC, hCountBound⟩ := OrbitalGaussian.primitiveCountBound_linear_exp
  let D := max 1 (4 * Real.pi * C)
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨2 * D, by linarith, ?_⟩
  intro h a k hs x hx f T B hf
  let m := carrierComplexity h a k
  let L := carrierBoundaryLengths a x
  let S := M.realize h a k hs x hx
  let vol := wpVolume G h (a + k) L
  let bound := 2 * D * (m : ℝ) * (1 + T) * exp T * B
  have hm : (1 : ℝ) ≤ (m : ℝ) := by
    have hs₁ := hs
    unfold Stable at hs₁
    exact_mod_cast (show 1 ≤ m by dsimp [m, carrierComplexity]; omega)
  have hT := hf.1
  have hB := hf.2.1
  have hBound : 0 ≤ bound := by
    have hD0 := zero_le_one.trans hD
    dsimp only [bound]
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
      have hN := hCount N.model N.boundary ho T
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
  have hPoint (X) : |huangFillingOrbital (S X) (longPart f) T| ≤ bound := by
    apply (long_filling_bound (S X) hf).trans
    have hD0 := zero_le_one.trans hD
    calc
      _ ≤ D * (m : ℝ) * exp T * (2 * T * B) :=
        mul_le_mul_of_nonneg_right (hshort (S X)) (by positivity)
      _ = 2 * D * (m : ℝ) * T * exp T * B := by ring
      _ ≤ bound := by
        dsimp only [bound]
        gcongr
        linarith
  have hfibre : huangCarrierFibre G M h a k hs x (longPart f) T =
      (∫ X, huangFillingOrbital (S X) (longPart f) T ∂G.wpMeasure h (a + k) L) / vol := by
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
          (f := fun X => huangFillingOrbital (S X) (longPart f) T)
          (Filter.Eventually.of_forall (fun X => by simpa only [Real.norm_eq_abs] using hPoint X)))
  · intro hBad
    have hEach (X) : huangFillingOrbital (S X) (longPart f) T = 0 := by
      unfold huangFillingOrbital
      apply Finset.sum_eq_zero
      intro γ hγ
      let N := S X
      have hγT : N.model.curves.length γ ≤ T :=
        ((S X).model.curves.mem_short T γ).mp (Finset.mem_filter.mp hγ).1
      have hlen : boundaryLength N.boundary ≤ 2 * N.model.curves.length γ := by
        by_cases ho : (interior N.model.surface.domain).Nonempty
        · exact hBoundary N.model N.boundary ho γ (Finset.mem_filter.mp hγ).2
        · exact weak_empty_boundary_length N.model N.boundary ho γ
      have hPerimeter : boundaryLength N.boundary = ∑ i, x i := by
        calc
          _ = ∑ i, N.model.curves.length (N.boundary.curve (N.boundaryIndex i)) :=
            (Equiv.sum_comp N.boundaryIndex _).symm
          _ = _ := Finset.sum_congr rfl (fun i _ => N.length_eq i)
      rw [hPerimeter] at hlen
      exact (not_lt_of_ge (hlen.trans (by linarith)) hBad).elim
    simp only [hEach, integral_zero, zero_div]

end WP.V5.Spectral.RecordsProof
