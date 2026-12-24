import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicAnalyticGap
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularCheeger
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicM1Reduction

/-! Relative Cheeger inequalities for the original Neumann form. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups _root_.Topology
open WP.Analysis.RelaxedCheeger
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.External.Classical

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "μ" => canonicalArea Γ C
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz

private theorem cheeger_mul_mass_le (H mass energy : ℝ≥0∞)
    (bound : ∀ h : ℝ≥0∞, h ≠ ⊤ → h ≤ H → h ^ (2 : ℕ) / 4 * mass ≤ energy) :
    H ^ (2 : ℕ) / 4 * mass ≤ energy := by
  by_cases hH : H = ⊤
  · subst H
    have hz : ((⊤ : ℝ≥0∞) ^ (2 : ℕ) / 4) ≠ 0 := by norm_num
    have hp := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp ENNReal.tendsto_ofReal_atTop
    have hd := ENNReal.Tendsto.div_const hp (Or.inr (by norm_num : (4 : ℝ≥0∞) ≠ 0))
    apply le_of_tendsto (ENNReal.Tendsto.mul_const hd (Or.inl hz))
    exact Filter.Eventually.of_forall (fun r : ℝ => bound (ENNReal.ofReal r) ENNReal.ofReal_ne_top le_top)
  · exact bound H hH le_rfl

/-- The relative BV infimum supplies the original full weak Neumann
gap on the same finite-area cut, including its cusp ends. -/
theorem finiteCut_neumann_gap_of_relative_BV :
    let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr (finiteCutQuotientSurface Δ hf F hs hd z hz).finite_area⟩
    ∀ (U : Space Γ C → ℂ) (hU : MemLp U 2 μ),
      cheeger μ ^ (2 : ℕ) / 4 * quotientCenteredSquareMass Γ C U (⨍ y, U y ∂μ) ≤
        neumannFormEnergy Γ C hI (hU.toLp U) := by
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr
    (finiteCutQuotientSurface Δ hf F hs hd z hz).finite_area⟩
  dsimp only
  intro U hU
  apply cheeger_mul_mass_le
  intro h hh hle
  have hb (D : Set (Space Γ C)) (hD : MeasurableSet D) (hFin : μ D ≠ ⊤)
      (hHalf : μ D ≤ μ univ / 2) :
      h * μ D ≤ perimeter μ D hD hFin := by
    by_cases hZero : μ D = 0
    · simp [hZero]
    by_cases hTop : perimeter μ D hD hFin = ⊤
    · rw [hTop]
      exact le_top
    let A : AdmissibleSet μ := ⟨D, hD, bot_lt_iff_ne_bot.mpr hZero, hHalf, lt_top_iff_ne_top.mpr hTop⟩
    have hA : cheeger μ ≤ perimeter μ D hD hFin / μ D :=
      iInf_le (fun B : AdmissibleSet μ =>
        perimeter μ B.val B.property.choose (measure_ne_top μ B.val) / μ B.val) A
    exact (ENNReal.le_div_iff_mul_le (Or.inl hZero) (Or.inl hFin)).mp (hle.trans hA)
  have hGap := WP.V5.EndpointCuts.finiteCut_neumann_cheeger_of_relative_perimeter
    Δ hf F hs hd z hz (h := h) hh hb
  have hc : h ^ (2 : ℕ) / 4 ≠ ⊤ := ENNReal.div_ne_top (ENNReal.pow_ne_top hh) (by norm_num)
  simpa only [ENNReal.ofReal_toReal hc] using hGap U hU

/-- The smooth finite-cut infimum gives the same Cheeger estimate with
the planar Sard and compact regular-level propositions made explicit. -/
theorem finiteCut_neumann_gap_of_smoothRelativeCheeger
    (hsard : ScalarPlanarSard)
    (hLevels : CompactRegularRelativeLevelComponents Δ hf F hs hd z hz) :
    ∀ (U : Space Γ C → ℂ) (hU : MemLp U 2 μ),
      smoothRelativeCheeger Γ C ^ (2 : ℕ) / 4 *
          quotientCenteredSquareMass Γ C U (⨍ y, U y ∂μ) ≤
        neumannFormEnergy Γ C hI (hU.toLp U) := by
  intro U hU
  apply cheeger_mul_mass_le
  intro h hh hle
  have hb (D : Set (Space Γ C)) (hD : SmoothRelativeCut Γ C D) :
      h * ENNReal.ofReal (smallerSideArea Γ C D) ≤ relativeCutLength Γ C D := by
    by_cases hm : 0 < smallerSideArea Γ C D
    · have hD' : smoothRelativeCheeger Γ C ≤
          relativeCutLength Γ C D / ENNReal.ofReal (smallerSideArea Γ C D) :=
        sInf_le ⟨D, hD, hm, rfl⟩
      exact (ENNReal.le_div_iff_mul_le
        (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hm)) (Or.inl ENNReal.ofReal_ne_top)).mp (hle.trans hD')
    · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hm), mul_zero]
      exact bot_le
  have hGap := finiteCut_neumann_cheeger_of_smooth_relative_cuts Δ hf F hs hd z hz
    (h := h) hsard hLevels hh hb
  have hc : h ^ (2 : ℕ) / 4 ≠ ⊤ := ENNReal.div_ne_top (ENNReal.pow_ne_top hh) (by norm_num)
  simpa only [ENNReal.ofReal_toReal hc] using hGap U hU

end WP.Spectral.RelativeGeodesic
