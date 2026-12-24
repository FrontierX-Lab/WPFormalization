import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCutTreeBasic
import Papers.WP.Proof.Geometry.ActualPieceCollarIncidence.ActualPieceTrimmedMassPositive
import Papers.WP.Proof.Spectral.ActualGeneralCuspNorm.Source

/-! Strong approximation and the mass inequality of Q.8 on the original weak form domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w z
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology BigOperators

namespace WP.V5.Stage1.PruningCutTreeBasic

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.PreassignedCut WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.ActualCoreMean
open WP.V5.Spectral.GeneralCuspNorm WP.V5.DenseSpectral.ActualDualEnergy

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance weakMassDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance weakMassFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)

private theorem L2_norm_sq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner u u)]
  exact integral_congr_ae (Eventually.of_forall fun _ => inner_self_eq_norm_sq (𝕜 := ℂ) _)

/-- Each actual masked core mean is a bounded linear functional on the
complete source L² space whenever that core has positive mass. -/
theorem continuous_original_core_mean
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F)
    (b : ℝ) (i : Fin (T.cut o).components)
    (hm : 0 < (nativeMaskedMeasure A T AC o X κ l p b i).real univ) :
    Continuous (fun u => ambientCoreMeanMap A T AC o X κ l p hp b u i) := by
  let μ := nativeMaskedMeasure A T AC o X κ l p b i
  let m := μ.real univ
  let q := closedPieceAmbientMap l.group F (p i)
  let J := nativeMaskedRestriction A T AC o X κ l p hp b i
  let M := (LinearMap.proj i).comp (ambientCoreMeanMap A T AC o X κ l p hp b)
  let : IsFiniteMeasure μ := nativeMaskedMeasure_finite A T AC o X κ l p hp b i
  have hbound (u : Lp ℂ 2 (OrbitSurface.area l.group)) : ‖J u‖ ≤ ‖u‖ := by
    have hleft : ENNReal.ofReal ‖J u‖ = eLpNorm (u ∘ q) 2 μ := by
      rw [ofReal_norm]
      exact Lp.enorm_toLp (nativeMaskedPullback_memLp A T AC o X κ l p hp b i u)
    have hright : ENNReal.ofReal ‖u‖ = eLpNorm u 2 (OrbitSurface.area l.group) := by
      rw [ofReal_norm, Lp.enorm_def]
    apply (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
    rw [hleft, hright]
    calc
      _ ≤ eLpNorm (u ∘ q) 2 (ConvexDomain.canonicalArea (pieceGroup l.group F (p i))
          (pieceDomain l.group F (p i))) := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eLpNorm u 2 ((OrbitSurface.area l.group).restrict
          (ambientComponentImage l.group F (p i))) :=
        eLpNorm_comp_measurePreserving
          ((Lp.memLp u).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
          (actual_closed_cut_measurePreserving l.group F (p i) (hp i))
      _ ≤ _ := eLpNorm_mono_measure _ Measure.restrict_le_self
  have hM (u : Lp ℂ 2 (OrbitSurface.area l.group)) :
      ‖M u‖ ≤ (Real.sqrt m)⁻¹ * ‖u‖ := by
    have h := mean_mass_jensen μ (J u) (Lp.memLp (J u))
    change m * ‖M u‖ ^ 2 ≤ _ at h
    rw [← L2_norm_sq_integral] at h
    have hm₀ : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
    have hh : Real.sqrt m * ‖M u‖ ≤ ‖J u‖ := by
      apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
      rw [mul_pow, Real.sq_sqrt hm.le]
      exact h
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hm₀).mpr (by simpa only [mul_comm] using hh.trans (hbound u))
  exact (M.mkContinuous (Real.sqrt m)⁻¹ hM).continuous

include hκ in
/-- Actual core averages are continuous at each cut vertex in the physical trimming range. -/
theorem continuous_original_core_mean_of_trim_bounds
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F)
    (b : ℝ) (hb₀ : 0 < b) (hb : ∀ e, H.length (κ e) < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (i : Fin (T.cut o).components) :
    Continuous (fun u => ambientCoreMeanMap A T AC o X κ l p hp b u i) := by
  classical
  let hs := PrimitiveTransport.mappedFiniteCut_simple (B).surface hc (B).curves l F₀
    (physicalCut_simple A T AC o X κ hκ)
  let hd := PrimitiveTransport.mappedFiniteCut_disjoint (B).surface hc (B).curves l F₀
    (physicalCut_disjoint A T AC o X κ hκ)
  let finite := source_lift_finite_area (B).surface hc l
  have hF : ∀ d ∈ F, Classes.length l.group d < b := by
    intro d hd'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hd'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    change Classes.length l.group (primitiveEquiv (B).surface hc (B).curves l
      (A.primitiveEquiv g n X (κ i))) < b
    rw [primitiveEquiv_length, A.length_eq]
    exact hb i
  apply continuous_original_core_mean A T AC o X κ l p hp b i
  rw [nativeMaskedMeasure_mass A T AC o X κ l p b i]
  have ha := actual_piece_trimmed_mass_pos l.group F hs hd (p i) (hp i) finite b hb₀.le hF hsmall
  exact ENNReal.toReal_pos ha.ne' (ne_top_of_le_ne_top
    (finiteCutQuotientSurface l.group finite F hs hd (p i) (hp i)).finite_area
    (measure_mono (subset_univ _)))

set_option maxHeartbeats 1800000 in
-- The source form core and the original masked means are used on one cut.
/-- The Q.8 mass inequality holds on the entire original weak H¹ form
domain. Core means are evaluated on the actual L² class of the weak
function. This estimate has no trace approximation premise. -/
theorem original_q8_weak_mass_bound
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (p i) = (R i).point '' intrinsicInterior (R i).model)
    (b : ℝ) (hb₀ : 0 < b) (hb : ∀ e, H.length (κ e) < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hgap : ∀ i, originalNeumannVarianceGap (pieceGroup l.group F (p i))
      (pieceDomain l.group F (p i)) (pieceDomain_interior_nonempty l.group F (p i) (hp i)) γ)
    (f : OrbitSurface l.group → ℂ) (hf : MemLp f 2 (OrbitSurface.area l.group))
    (hE : weakEnergy l.group f < ⊤) :
    let m := fun i => (nativeMaskedMeasure A T AC o X κ l p b i).real univ
    let a := ambientCoreMeanMap A T AC o X κ l p hp b (hf.toLp f)
    ‖hf.toLp f‖ ^ 2 ≤ (1 + 4 * b) * (∑ i, m i * ‖a i‖ ^ 2) +
      (52 / γ) * (weakEnergy l.group f).toReal := by
  classical
  dsimp only
  let hform := ApprovedClassical.actual_form_dictionary l.group hG f hf
  have hE' : energy l.group hG (hf.toLp f) < ⊤ := by rw [hform]; exact hE
  obtain ⟨u, hu, _, hfinite, hL2, _, hEnergy⟩ :=
    actual_original_finite_energy_compact_approximation l.group hG (hf.toLp f) hE'
  obtain ⟨e, hBasic⟩ := original_q8_on_smooth A T AC Cuts o X κ hκ l p hp hY b hb₀ hb hsmall
    hG γ hγ hγ₁ hgap
  let m := fun i => (nativeMaskedMeasure A T AC o X κ l p b i).real univ
  let a := ambientCoreMeanMap A T AC o X κ l p hp b
  let uL (j : ℕ) := (hu j).2.toLp (u j)
  have hMean (i : Fin (T.cut o).components) :
      Tendsto (fun j => a (uL j) i) atTop (𝓝 (a (hf.toLp f) i)) :=
    (continuous_original_core_mean_of_trim_bounds A T AC o X κ hκ l
      p hp b hb₀ hb hsmall i).continuousAt.tendsto.comp hL2
  have hsum : Tendsto (fun j => ∑ i, m i * ‖a (uL j) i‖ ^ 2) atTop
      (𝓝 (∑ i, m i * ‖a (hf.toLp f) i‖ ^ 2)) :=
    tendsto_finsetSum _ (fun i _ => ((hMean i).norm.pow 2).const_mul (m i))
  have hrealE : Tendsto (fun j => (energy l.group hG (uL j)).toReal) atTop
      (𝓝 (weakEnergy l.group f).toReal) := by
    rw [← hform]
    exact (ENNReal.continuousAt_toReal hE'.ne).tendsto.comp hEnergy
  exact le_of_tendsto_of_tendsto (hL2.norm.pow 2)
    ((hsum.const_mul (1 + 4 * b)).add (hrealE.const_mul (52 / γ)))
    (Eventually.of_forall fun j => (hBasic (u j) (hu j) (hfinite j)).1)

end WP.V5.Stage1.PruningCutTreeBasic
