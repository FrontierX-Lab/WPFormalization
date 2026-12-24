import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningFiniteTrial
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningPhysicalCutoffTransfer
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningRadialScreen
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningActualO2Cutoff

/-! Local failure estimates on the actual one-boundary WP slice. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose

open WP.V5.DenseGeometry
open Set MeasureTheory Filter
open scoped ENNReal _root_.Topology UpperHalfPlane MatrixGroups

namespace WP.V5.CuspOpening

open WP.V5.Brownian.BC.FiniteForestGeometry
open WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.External WP.External.HyperbolicPacking
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.OpeningHead
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.ModifiedArea WP.V5.Spectral.CuspRelative
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- Transfer an old exceptional-set estimate to the actual mixed
failure event under the exact finite-mass opening coefficient. -/
theorem opening_error_bound_of_mixture {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (F : X → Y) (hF : Measurable F)
    (hμ : 0 < (μ univ).toReal) (hν : 0 < (ν univ).toReal)
    (R : Measure Y) (hR : IsProbabilityMeasure R)
    (δ κ : ℝ) (hδ : 0 ≤ δ) (hκ : 0 ≤ κ)
    (hDef : 0 ≤ 1 - (μ univ).toReal / (ν univ).toReal ∧
      1 - (μ univ).toReal / (ν univ).toReal ≤ δ)
    (h : let p := (μ univ).toReal / (ν univ).toReal
      (ν univ)⁻¹ • ν = ENNReal.ofReal p • Measure.map F ((μ univ)⁻¹ • μ) +
        ENNReal.ofReal (1 - p) • R)
    (bad : Set Y) (hb : NullMeasurableSet bad ν)
    (old : Set X) (ho : ((μ univ)⁻¹ • μ) old ≤ ENNReal.ofReal κ)
    (he : ∀ᵐ X ∂((μ univ)⁻¹ • μ), X ∉ old → F X ∉ bad) :
    ν bad ≤ ENNReal.ofReal (κ + δ) * ν univ := by
  let p := (μ univ).toReal / (ν univ).toReal
  let ρ := (μ univ)⁻¹ • μ
  have hd := opening_raw_domination_of_mixture μ ν F hF hμ hν R h
  have hAc : ρ.map F ≪ ν := by
    intro U hU
    rw [show ρ = (μ univ)⁻¹ • μ from rfl, Measure.map_smul _ hF.aemeasurable,Measure.smul_apply,
      show (Measure.map F μ) U = 0 from le_zero_iff.mp ((hd U).trans hU.le),smul_zero]
  have hPre : (ρ.map F) bad ≤ ENNReal.ofReal κ := by
    rw [Measure.map_apply₀ hF.aemeasurable (hb.mono_ac hAc)]
    apply le_trans _ ho
    apply measure_mono_ae
    filter_upwards [he] with X hX
    exact fun hx => by_contra fun hn => hX hn hx
  obtain ⟨hn₀,hn⟩ := ENNReal.toReal_pos_iff.mp hν
  have hp : p ≤ 1 := sub_nonneg.mp hDef.1
  have hsize : R bad ≤ 1 := (measure_mono (subset_univ _)).trans hR.measure_univ.le
  apply (ENNReal.div_le_iff hn₀.ne' hn.ne).mp
  rw [div_eq_mul_inv,mul_comm]
  change ((ν univ)⁻¹ • ν) bad ≤ _
  change (ν univ)⁻¹ • ν = ENNReal.ofReal p • ρ.map F + ENNReal.ofReal (1 - p) • R at h
  rw [h,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  calc
    _ ≤ 1 * ENNReal.ofReal κ + ENNReal.ofReal δ * 1 := by
      exact add_le_add (mul_le_mul' ((ENNReal.ofReal_le_ofReal hp).trans_eq ENNReal.ofReal_one)
        hPre) (mul_le_mul' (ENNReal.ofReal_le_ofReal hDef.2) hsize)
    _ = _ := by rw [one_mul,mul_one,ENNReal.ofReal_add hκ hδ]

open WP.V5.DenseCapCount WP.V5.Local.FN

/-- Under a finite law, failure of the original cutoff in a fixed
physical slice is measurable for the completion. -/
theorem opening_fixed_slice_failure_null {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry Ψ}
    {H : HyperbolicCurveGeometry G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}
    (J : ClassicalBorderedSlices W) (g n : ℕ) (hs : WP.Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) (a E : ℝ≥0∞)
    (μ : Measure (G.Moduli g n L)) [IsFiniteMeasure μ] :
    NullMeasurableSet {Y | ¬ originalSliceHasOpeningCutoff J g n hs L hL a E Y} μ := by
  let Z := {i | L i = 0}
  let l : LengthFace n Z := ⟨L,fun i => ⟨fun h => h,fun h => (hL i).lt_of_ne (Ne.symm h)⟩⟩
  let P := (W.typeData g n hs).referencePeripheral
  let e := (J.typeSource g n hs).toOriginal L hL
  let f := moduliSlice P l ∘ e.symm
  have hf : Measurable f := (measurable_moduliSlice P l).comp e.symm.measurable
  let Q := {Y | ¬totalModuliHasOpeningCutoff P Z a E Y}
  obtain ⟨U,hU,_,he,_⟩ := total_opening_cutoff_borel_rejection_finite P Z ⟨Complex.I,by simp⟩
    a E (μ.map f)
  have hQ : NullMeasurableSet Q (μ.map f) := ⟨U,hU,he.symm⟩
  have hpre : f ⁻¹' Q = {Y | ¬ originalSliceHasOpeningCutoff J g n hs L hL a E Y} := by
    ext Y
    exact (total_moduli_opening_cutoff_slice P Z (L := l) (e.symm Y) a E).not
  rw [←hpre]
  exact hQ.preimage (MeasurePreserving.quasiMeasurePreserving ⟨hf,rfl⟩)

private theorem localBudgetOfOpening (N : ℕ) {K L C C' x Y : ℝ} (M : NNReal)
    (hC : 0 < C) (hC' : 0 < C') (hK : 3 ≤ K)
    (hLower : K ≤ (N : ℝ) + 2) (hUpper : (N : ℝ) + 2 ≤ 2 * K + 2)
    (hx : 0 < x) (hxL : x ≤ L) (hY₀ : 0 < Y) (hu' : 1 < Real.sqrt ((N : ℝ) + 2))
    {Γ : SurfaceGroup} {A E : ℝ≥0∞}
    (hArea₀ : A ≤ ENNReal.ofReal (C * Real.sqrt ((N : ℝ) + 2)))
    (hEnergy₀ : E ≤ ENNReal.ofReal (C / Real.log (Real.sqrt ((N : ℝ) + 2))))
    (hLocal : HasActualCoreOpeningCutoff Γ (A + ENNReal.ofReal (C' * x))
      (E + ENNReal.ofReal (C' * (M : ℝ) ^ 2 * x ^ 2 * Y))) :
    HasActualCoreOpeningCutoff Γ
      (ENNReal.ofReal (max (2 * C) C' * (Real.sqrt K + L)))
      (ENNReal.ofReal (max (2 * C) (C' * (M : ℝ) ^ 2) * ((Real.log K)⁻¹ + L ^ 2 * Y))) := by
  let Cₐ := max (2*C) C'
  let Cₑ := max (2*C) (C'*(M:ℝ)^2)
  let u := Real.sqrt ((N:ℝ)+2)
  have hK₀ : 0 < K := by linarith only [hK]
  have hL₀ : 0 < L := hx.trans_le hxL
  intro l
  obtain ⟨ψ,hCont,hLip,hR,hPlateau,hArea₁,hEnergy₁⟩ := hLocal l
  refine ⟨ψ,hCont,hLip,hR,hPlateau,hArea₁.trans ((add_le_add hArea₀ le_rfl).trans ?_),
    hEnergy₁.trans ((add_le_add hEnergy₀ le_rfl).trans ?_)⟩
  · rw [←ENNReal.ofReal_add (by positivity : 0 ≤ C*u) (mul_nonneg hC'.le hx.le)]
    apply ENNReal.ofReal_le_ofReal
    have hu₂ : u ≤ 2*Real.sqrt K := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [mul_pow,Real.sq_sqrt hK₀.le,Real.sq_sqrt (by positivity)]
      linarith only [hK,hUpper]
    have hA₁ : C*u ≤ Cₐ*Real.sqrt K := calc
      _ ≤ C*(2*Real.sqrt K) := mul_le_mul_of_nonneg_left hu₂ hC.le
      _ = (2*C)*Real.sqrt K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    have hA₂ : C'*x ≤ Cₐ*L := (mul_le_mul_of_nonneg_left hxL hC'.le).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hL₀.le)
    exact (add_le_add hA₁ hA₂).trans_eq (by ring)
  · have hlogu := Real.log_pos hu'
    rw [←ENNReal.ofReal_add (by positivity : 0 ≤ C/Real.log u)
      (by positivity : 0 ≤ C'*(M:ℝ)^2*x^2*Y)]
    apply ENNReal.ofReal_le_ofReal
    have hlogK : 0 < Real.log K := Real.log_pos (by linarith only [hK])
    have hLog := Real.log_le_log hK₀ hLower
    have huSq : u^2 = (N:ℝ)+2 := Real.sq_sqrt (by positivity)
    rw [←huSq,Real.log_pow] at hLog
    norm_num at hLog
    have hE₁ : C/Real.log u ≤ Cₑ*(Real.log K)⁻¹ := by
      rw [←div_eq_mul_inv,div_le_div_iff₀ hlogu hlogK]
      calc
        _ ≤ C*(2*Real.log u) := mul_le_mul_of_nonneg_left hLog hC.le
        _ = (2*C)*Real.log u := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hlogu.le
    have hXSq := (sq_le_sq₀ hx.le hL₀.le).mpr hxL
    have hE₂ : C'*(M:ℝ)^2*x^2*Y ≤ Cₑ*(L^2*Y) := calc
      _ ≤ C'*(M:ℝ)^2*L^2*Y := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hXSq (by positivity)) hY₀.le
      _ = (C'*(M:ℝ)^2)*(L^2*Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact (add_le_add hE₁ hE₂).trans_eq (by ring)

set_option maxHeartbeats 3500000 in
-- Quantitative estimates on the old and opened representatives share one labelled encoding.
/-- Local mixed-fibre failure at the original area and energy budgets.
The defect depends on the actual waist x, uniformly up to the cutoff L. -/
theorem joint_opening_local_bad_bound :
    ∃ ε b Cₐ Cₑ Cₙ U : ℝ, 0 < ε ∧ 0 < b ∧ 0 < Cₐ ∧ 0 < Cₑ ∧ 0 < Cₙ ∧ 0 < U ∧
    ∀ (N : ℕ) (hN : 2 ≤ N) (K L H₀ x : ℝ), 3 ≤ K → K ≤ ((N + 2 : ℕ) : ℝ) →
      ((N + 2 : ℕ) : ℝ) ≤ 2 * K + 2 → U ≤ Real.sqrt K → 0 ≤ H₀ → ∀ (hx : 0 < x),
      x ≤ L → L * (H₀ + 2 + b⁻¹) ≤ ε →
      let μ := (G₀).wpMeasure 0 (N + 2) (oneBoundaryLengths (N + 2) x)
      let a := ENNReal.ofReal (Cₐ * (Real.sqrt K + L))
      let e := ENNReal.ofReal (Cₑ * ((Real.log K)⁻¹ + L ^ 2 * (H₀ + 2 + b⁻¹)))
      μ {Y | ¬ originalSliceHasOpeningCutoff J₀ 0 (N + 2) (by unfold WP.Stable; omega)
        (oneBoundaryLengths (N + 2) x) (oneBoundaryLengths_nonneg _ _ hx.le) a e Y} ≤
        ENNReal.ofReal (Cₙ * resistanceFailureRate (Real.sqrt ((N + 2 : ℕ) : ℝ)) +
          x ^ 2 / 16) * μ univ := by
  obtain ⟨M,u₀,C,hu₀,hC,hOld⟩ := joint_opening_old_radial_screen
  obtain ⟨ε,C',hε,hC',hOpen⟩ := original_actual_finite_degree_one_opening_cutoff
  let Cₐ := max (2*C) C'
  let Cₑ := max (2*C) (C'*(M:ℝ)^2)
  have hA : 0 < Cₐ := hC'.trans_le (le_max_right _ _)
  have hE : 0 < Cₑ := lt_of_lt_of_le (by positivity : 0 < 2*C) (le_max_left _ _)
  refine ⟨ε,capCircumference,Cₐ,Cₑ,C,u₀,hε,capCircumference_pos,hA,hE,hC,
    zero_lt_one.trans hu₀,?_⟩
  intro N hN K L H₀ x hK hLower hUpper hU hH hx hxL hSmall μ a e
  let hs : WP.Stable 0 (N + 2) := by unfold WP.Stable; omega
  let W := (W₀).typeData 0 (N + 2) hs
  let D := actualFiniteWPDictionary W
  let J := (J₀).typeSource 0 (N + 2) hs
  let F := actualFiniteWPNormalizedGeometrySource
  let u := Real.sqrt ((N:ℝ)+2)
  let Y := H₀ + 2 + capCircumference⁻¹
  push_cast at hLower hUpper ⊢
  have hu : u₀ ≤ u := hU.trans (Real.sqrt_le_sqrt hLower)
  have hu' := hu₀.trans_le hu
  have hY : 1 < Y := by
    dsimp only [Y]
    linarith only [hH,inv_nonneg.mpr capCircumference_pos.le]
  have hY₀ := zero_lt_one.trans hY
  have hxY : x*Y ≤ ε := (mul_le_mul_of_nonneg_right hxL hY₀.le).trans hSmall
  obtain ⟨oldBad,_,hBad,hTrial⟩ := hOld N hN hs hu
  obtain ⟨f,_,hF,hg,h0,hDef,R,hR,hLaw⟩ := opening_physical_positive_mixture J hx (by omega)
  have hTransfer := opening_cutoff_of_degree_one_geometry J hx f hg
  have hPos := WP.V5.CoefficientsVolume.actual_cusp_volume_positive _ G₀ 0 (N + 2) hs (by omega)
  have hPos' : 0 < (μ univ).toReal := hPos.trans_le
    (htsphere_boundary_volume_proved _ G₀ _ (by omega) _
      (oneBoundaryLengths_nonneg _ _ hx.le)).1
  let _ : IsFiniteMeasure μ := ⟨(ENNReal.toReal_pos_iff.mp hPos').2⟩
  have hNull := opening_fixed_slice_failure_null J₀ 0 (N + 2) hs _
    (oneBoundaryLengths_nonneg _ _ hx.le) a e μ
  have hκ : 0 ≤ C * resistanceFailureRate u := by
    have := Real.log_pos hu'
    unfold resistanceFailureRate
    positivity
  refine opening_error_bound_of_mixture ((G₀).wpMeasure 0 (N + 2) (fun _ => 0))
    μ (f ∘ D.encode) hF hPos hPos' R hR (x^2/16) (C * resistanceFailureRate u)
    (by positivity) hκ ⟨h0,hDef⟩ hLaw
    {Y | ¬ originalSliceHasOpeningCutoff J₀ 0 (N + 2) hs _
      (oneBoundaryLengths_nonneg _ _ hx.le) a e Y} hNull oldBad hBad ?_
  filter_upwards [hTrial,hTransfer] with X hTrial hTransfer
  intro hGood hBadCap
  obtain ⟨ht,_,φ,_,_,hφ,hRange,hArea₀,hEnergy₀,_,hHigh⟩ := hTrial hGood
  let t : Common.StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
  have hLocal := hOpen t (F.realize t) hx hY hxY φ M hφ hRange (hHigh H₀ hH)
  have hBudget := localBudgetOfOpening N M hC hC' hK hLower hUpper hx hxL hY₀ hu'
    hArea₀ hEnergy₀ hLocal
  exact hBadCap ((hTransfer ht a e).mpr hBudget)

end WP.V5.CuspOpening
