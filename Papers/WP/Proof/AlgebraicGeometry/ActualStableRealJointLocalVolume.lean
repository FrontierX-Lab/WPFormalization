import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSliceLimit

/-! Volume on a measured space from its chart pushforwards and local L¹ convergence.
The input is an equality of measures and a limit on each chart, with no scalar volume law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)

open MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows

variable {N : ℕ} (U : (domains hr).FiniteCover N)
local notation "V" => RealModel (WP.dimension g n)

open Set

private theorem mass_of_pushforwards {X Q : Type} [MeasureSpace X] [MeasurableSpace Q]
    (ν : Measure Q) (π : Fin N → X → Q) (v : Fin N → X → ℝ)
    (hπ : ∀ k, Measurable (π k)) (hv : ∀ k, Integrable (v k))
    (hn : ∀ k, 0 ≤ᵐ[volume] v k)
    (hm : ν = ∑ k, (volume.withDensity (fun z => ENNReal.ofReal (v k z))).map (π k)) :
    ν univ ≠ ⊤ ∧ (ν univ).toReal = ∑ k, ∫ z, v k z := by
  have hp (k : Fin N) : 0 ≤ ∫ z, v k z := integral_nonneg_of_ae (hn k)
  have he : ν univ = ENNReal.ofReal (∑ k, ∫ z, v k z) := by
    rw [hm, Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg (fun k _ => hp k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Measure.map_apply (hπ k) MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal (hv k) (hn k)]
  rw [he]
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => hp k)⟩

theorem local_volume_polynomial {Q : Type} [MeasurableSpace Q] (ν : Measure Q)
    (w : FormTwo hr) (c : CuspLaw hr w) (L : Fin n → ℝ)
    (Ω : ℕ → FormTwo hr) (s : ∀ j, SliceLaw hr w (Ω j) L)
    (π : Fin N → V → Q) (v : Fin N → V → ℝ) (hπ : ∀ k, Measurable (π k))
    (hv : ∀ k, Integrable (v k)) (hn : ∀ k, 0 ≤ᵐ[volume] v k)
    (hm : ν = ∑ k, (volume.withDensity (fun z => ENNReal.ofReal (v k z))).map (π k))
    (h : ∀ k, Tendsto (fun j => ∫ z, ‖weightedDensity hr U (Ω j) k z - v k z‖) atTop (𝓝 0)) :
    ν univ ≠ ⊤ ∧ (ν univ).toReal =
      ∑ d ∈ WP.degreeTuples g n, geometricBracket (classesFromCusp hr w c) d *
        ∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ (d i) * (2 * d i + 1).factorial) := by
  obtain ⟨hf, he⟩ := mass_of_pushforwards ν π v hπ hv hn hm
  exact ⟨hf, he.trans (local_limit_polynomial hr U w c L Ω s v hv h)⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
