import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenCoareaGlobal
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenCriticalArea
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenEnergySlabs
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenProfileBound

/-! Exact unit flux and one-sided volume coarea for the same actual positive
Green slabs on the original surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

theorem greenGradientNorm_nonneg
    (Γ : Subgroup SL(2, ℝ)) (U : Set (OrbitSurface Γ)) (o : OrbitSurface Γ)
    (u : OrbitSurface Γ → ℝ)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (q : OrbitSurface Γ) : 0 ≤ greenGradientNorm Γ U o u hHarmonic q := by
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
  unfold greenGradientNorm
  rw [OrbitSurface.descend_projection]
  split <;> positivity

private theorem actual_green_bochner_coarea_slab
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (o : OrbitSurface Γ) (ho : o ∈ U)
    (u : OrbitSurface Γ → ℝ) (hCont : ContinuousOn u (closure U \ {o}))
    (hBdy : ∀ q ∈ frontier U, u q = 0) (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (g : OrbitSurface Γ → ℝ) (hg : Measurable g) (hg₀ : ∀ q, 0 ≤ g q) :
    let w := greenGradientNorm Γ U o u hHarmonic
    let A := OrbitSurface.area Γ
    let B := {q ∈ U \ {o} | u q ∈ Ioo a b}
    let R := {q ∈ U \ {o} | 0 < w q}
    let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
    let M := ∫⁻ q in B ∩ R, ENNReal.ofReal (w q) * ENNReal.ofReal (g q) ∂A
    let F (t : ℝ) := ∫ q in frontier (positiveGreenSuperlevel U o u t), g q ∂H
    M ≠ ⊤ → IntervalIntegrable F volume a b ∧ (∫ t in a..b, F t) = M.toReal := by
  dsimp only
  intro hMass
  let O := U \ {o}
  let w := greenGradientNorm Γ U o u hHarmonic
  let A := OrbitSurface.area Γ
  let B := {q ∈ O | u q ∈ Ioo a b}
  let R := {q ∈ O | 0 < w q}
  let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
  let T (t : ℝ) := frontier (positiveGreenSuperlevel U o u t)
  let M := ∫⁻ q in B ∩ R, ENNReal.ofReal (w q) * ENNReal.ofReal (g q) ∂A
  let F (t : ℝ) := ∫ q in T t, g q ∂H
  let L (t : ℝ) := ∫⁻ q in (B ∩ R) ∩ {q | u q = t}, ENNReal.ofReal (g q) ∂H
  have hO : IsOpen O := hU.sdiff isClosed_singleton
  have hCO : ContinuousOn u O := hCont.mono (sdiff_subset_sdiff_left subset_closure)
  have hB : IsOpen B := hCO.isOpen_inter_preimage hO isOpen_Ioo
  have hGeo := actual_green_coarea_on_noncritical Γ U hU o u hCO hHarmonic B
    hB.measurableSet (ENNReal.ofReal ∘ g) hg.ennreal_ofReal
  change Measurable L ∧ M = ∫⁻ t, L t at hGeo
  obtain ⟨hLM, hL⟩ := hGeo
  have hZero (t : ℝ) (ht : t ∉ Ioo a b) : L t = 0 := by
    have hEmpty : (B ∩ R) ∩ {q | u q = t} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q hq =>
      ht (hq.2 ▸ hq.1.1.2)
    simp [L, hEmpty]
  have hMassEq : (∫⁻ t in Ioo a b, L t) = M := by
    rw [← lintegral_indicator measurableSet_Ioo, hL]
    apply lintegral_congr
    intro t
    by_cases ht : t ∈ Ioo a b <;> simp [ht, hZero t]
  have hPoint (t : ℝ) (ht : t ∈ Ioo a b) (hReg : GreenRegularLevel Γ U o u t) :
      F t = (L t).toReal := by
    have hT := actual_green_regular_level_eq_frontier Γ U hU o ho u hCont hBdy hPole t
      (ha.trans ht.1) hReg
    have hEq : (B ∩ R) ∩ {q | u q = t} = T t := by
      rw [show T t = {q ∈ O | u q = t} from hT]
      ext q
      constructor
      · rintro ⟨hq, he⟩
        exact ⟨hq.1.1, he⟩
      · rintro ⟨hq, he⟩
        have hp := greenGradientNorm_pos_on_regular Γ U o u hHarmonic t hReg q hq he
        exact ⟨⟨⟨hq, he.symm ▸ ht⟩, ⟨hq, hp⟩⟩, he⟩
    unfold F L
    rw [hEq, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg₀) hg.aestronglyMeasurable]
  have hAE : F =ᵐ[volume.restrict (Ioo a b)] fun t => (L t).toReal := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b)),
      ae_restrict_of_ae (actual_green_ae_regular_level Γ U hU o u hHarmonic)
        (s := Ioo a b)] with t ht hr
    exact hPoint t ht hr
  have hM' : (∫⁻ t in Ioo a b, L t) ≠ ⊤ := hMassEq ▸ hMass
  have hInt : IntegrableOn (fun t => (L t).toReal) (Ioo a b) volume :=
    integrable_toReal_of_lintegral_ne_top hLM.aemeasurable hM'
  have hFI : IntervalIntegrable F volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 (hInt.congr hAE.symm)
  change IntervalIntegrable F volume a b ∧ (∫ t in a..b, F t) = M.toReal
  refine ⟨hFI, ?_⟩
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, integral_congr_ae hAE,
    integral_toReal hLM.aemeasurable (ae_lt_top hLM hM'), hMassEq]


/-- The real boundary flux has integral `b - a` on every positive slab of
the original Green function with weak unit source. -/
theorem actual_green_unit_flux_slabs
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hCompact : IsCompact (closure U))
    (o : OrbitSurface Γ) (ho : o ∈ U) (u : OrbitSurface Γ → ℝ)
    (hCont : ContinuousOn u (closure U \ {o}))
    (hBoundary : ∀ q ∈ frontier U, u q = 0) (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (hUnit : HasGreenUnitSource Γ U o u hHarmonic)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    let w := greenGradientNorm Γ U o u hHarmonic
    let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
    let F (t : ℝ) := ∫ q in frontier (positiveGreenSuperlevel U o u t), w q ∂H
    IntervalIntegrable F volume a b ∧ (∫ t in a..b, F t) = b - a := by
  classical
  let O := U \ {o}
  let w := greenGradientNorm Γ U o u hHarmonic
  let A := OrbitSurface.area Γ
  let B := {q ∈ O | u q ∈ Ioo a b}
  let R := {q ∈ O | 0 < w q}
  let M := ∫⁻ q in B ∩ R, ENNReal.ofReal (w q) * ENNReal.ofReal (w q) ∂A
  have hO : IsOpen O := hU.sdiff isClosed_singleton
  have hCO : ContinuousOn u O := hCont.mono (sdiff_subset_sdiff_left subset_closure)
  have hBM : MeasurableSet B := (hCO.isOpen_inter_preimage hO isOpen_Ioo).measurableSet
  have hRM : MeasurableSet R :=
    ((greenGradientNorm_continuousOn Γ U o u hHarmonic hU).isOpen_inter_preimage hO isOpen_Ioi).measurableSet
  have hNonneg := greenGradientNorm_nonneg Γ U o u hHarmonic
  have hEnergy := actual_green_gradient_energy_lintegral_slabs Γ U hU hCompact o ho u hCont
    hBoundary hPole hHarmonic hUnit a b ha hab
  change (∫⁻ q in B, ENNReal.ofReal (w q ^ 2) ∂A) = ENNReal.ofReal (b - a) at hEnergy
  have hMassEq : M = ENNReal.ofReal (b - a) := by
    change (∫⁻ q in B ∩ R, ENNReal.ofReal (w q) * ENNReal.ofReal (w q) ∂A) = _
    have hsquare (q : OrbitSurface Γ) : ENNReal.ofReal (w q) * ENNReal.ofReal (w q) =
        ENNReal.ofReal (w q ^ 2) := by rw [pow_two, ENNReal.ofReal_mul (hNonneg q)]
    simp_rw [hsquare]
    rw [← hEnergy]
    rw [← lintegral_indicator (hBM.inter hRM), ← lintegral_indicator hBM]
    apply lintegral_congr
    intro q
    by_cases hq : q ∈ B
    · by_cases hr : q ∈ R
      · simp [hq, hr]
      · have hN : ¬0 < w q := fun hp => hr ⟨hq.1, hp⟩
        have h0 : w q = 0 := le_antisymm (le_of_not_gt hN) (hNonneg q)
        simp [hq, hr, h0]
    · simp [hq]
  have hM : M ≠ ⊤ := hMassEq ▸ ENNReal.ofReal_ne_top
  have h := actual_green_bochner_coarea_slab Γ U hU o ho u hCont hBoundary hPole hHarmonic
    a b ha hab w (greenGradientNorm_measurable Γ U hU o u hHarmonic) hNonneg hM
  change _ ∧ (∫ t in a..b,
    (∫ q in frontier (positiveGreenSuperlevel U o u t), w q ∂Measure.hausdorffMeasure 1)) =
      M.toReal at h
  rw [hMassEq, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h
  exact h

private theorem actual_green_inverse_flux_slabs_mass
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hFinite : OrbitSurface.area Γ U ≠ ⊤)
    (o : OrbitSurface Γ) (ho : o ∈ U) (u : OrbitSurface Γ → ℝ)
    (hCont : ContinuousOn u (closure U \ {o}))
    (hBoundary : ∀ q ∈ frontier U, u q = 0) (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    let w := greenGradientNorm Γ U o u hHarmonic
    let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
    let I (t : ℝ) := ∫ q in frontier (positiveGreenSuperlevel U o u t), (w q)⁻¹ ∂H
    let B := {q ∈ U \ {o} | u q ∈ Ioo a b}
    let R := {q ∈ U \ {o} | 0 < w q}
    IntervalIntegrable I volume a b ∧
      (∫ t in a..b, I t) = (OrbitSurface.area Γ (B ∩ R)).toReal := by
  classical
  let O := U \ {o}
  let w := greenGradientNorm Γ U o u hHarmonic
  let A := OrbitSurface.area Γ
  let B := {q ∈ O | u q ∈ Ioo a b}
  let R := {q ∈ O | 0 < w q}
  let M := ∫⁻ q in B ∩ R, ENNReal.ofReal (w q) * ENNReal.ofReal (w q)⁻¹ ∂A
  have hO : IsOpen O := hU.sdiff isClosed_singleton
  have hCO : ContinuousOn u O := hCont.mono (sdiff_subset_sdiff_left subset_closure)
  have hBM : MeasurableSet B := (hCO.isOpen_inter_preimage hO isOpen_Ioo).measurableSet
  have hRM : MeasurableSet R :=
    ((greenGradientNorm_continuousOn Γ U o u hHarmonic hU).isOpen_inter_preimage hO isOpen_Ioi).measurableSet
  have hMassEq : M = A (B ∩ R) := by
    have hEq : (∫⁻ q in B ∩ R, ENNReal.ofReal (w q) * ENNReal.ofReal (w q)⁻¹ ∂A) =
        ∫⁻ _q in B ∩ R, (1 : ℝ≥0∞) ∂A := by
      apply setLIntegral_congr_fun (hBM.inter hRM)
      intro q hq
      have hp : 0 < w q := hq.2.2
      change ENNReal.ofReal (w q) * ENNReal.ofReal ((w q)⁻¹) = 1
      rw [← ENNReal.ofReal_mul hp.le, mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one]
    exact hEq.trans (by rw [setLIntegral_const, one_mul])
  have hM : M ≠ ⊤ := hMassEq ▸ ne_top_of_le_ne_top hFinite (measure_mono fun _ hq => hq.1.1.1)
  have hg : Measurable (fun q => (w q)⁻¹) :=
    (greenGradientNorm_measurable Γ U hU o u hHarmonic).inv
  have hg₀ (q : OrbitSurface Γ) : 0 ≤ (w q)⁻¹ :=
    inv_nonneg.mpr (greenGradientNorm_nonneg Γ U o u hHarmonic q)
  have h := actual_green_bochner_coarea_slab Γ U hU o ho u hCont hBoundary hPole hHarmonic
    a b ha hab (fun q => (w q)⁻¹) hg hg₀ hM
  dsimp only at h ⊢
  exact ⟨h.1, h.2.trans (congrArg ENNReal.toReal hMassEq)⟩

/-- Inverse-gradient coarea counts the physical area of the noncritical
part of the slab. This controls the decrease of total actual superlevel
area even if one leaves the critical set unremoved. -/
theorem actual_green_inverse_flux_slabs
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hFinite : OrbitSurface.area Γ U ≠ ⊤)
    (o : OrbitSurface Γ) (ho : o ∈ U) (u : OrbitSurface Γ → ℝ)
    (hCont : ContinuousOn u (closure U \ {o}))
    (hBoundary : ∀ q ∈ frontier U, u q = 0) (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    let w := greenGradientNorm Γ U o u hHarmonic
    let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
    let I (t : ℝ) := ∫ q in frontier (positiveGreenSuperlevel U o u t), (w q)⁻¹ ∂H
    let v := greenSuperlevelArea Γ U o u
    IntervalIntegrable I volume a b ∧ (∫ t in a..b, I t) ≤ v a - v b := by
  classical
  let O := U \ {o}
  let w := greenGradientNorm Γ U o u hHarmonic
  let A := OrbitSurface.area Γ
  let B := {q ∈ O | u q ∈ Ioo a b}
  let R := {q ∈ O | 0 < w q}
  let D (t : ℝ) := positiveGreenSuperlevel U o u t
  have h := actual_green_inverse_flux_slabs_mass Γ U hU hFinite o ho u hCont hBoundary hPole
    hHarmonic a b ha hab
  dsimp only at h ⊢
  refine ⟨h.1, h.2.le.trans ?_⟩
  change (A (B ∩ R)).toReal ≤ (A (D a)).toReal - (A (D b)).toReal
  have hU' (t : ℝ) : D t ⊆ U := fun _ hq => hq.1
  have hFin (t : ℝ) : A (D t) ≠ ⊤ := ne_top_of_le_ne_top hFinite (measure_mono (hU' t))
  have hDM : MeasurableSet (D b) := (positive_green_superlevel_open_and_closure U hU o ho u
    hCont hBoundary hPole b (ha.trans_le hab)).1.measurableSet
  have hSub : D b ⊆ D a := fun q hq => ⟨hq.1, hq.2.imp id (fun h => hab.trans_lt h)⟩
  have hSlab : B ∩ R ⊆ D a \ D b := by
    rintro q ⟨⟨hq, ht⟩, _⟩
    refine ⟨⟨hq.1, Or.inr ht.1⟩, ?_⟩
    rintro ⟨_, hpo | hb⟩
    · exact hq.2 hpo
    · exact ht.2.not_ge hb.le
  calc
    _ ≤ (A (D a \ D b)).toReal := ENNReal.toReal_mono
      (ne_top_of_le_ne_top (hFin a) (measure_mono sdiff_subset)) (measure_mono hSlab)
    _ = _ := by
      rw [measure_sdiff hSub hDM.nullMeasurableSet (hFin b),
        ENNReal.toReal_sub_of_le (measure_mono hSub) (hFin a)]

/-- Every level of the original Green function within its punctured domain
has zero physical area, including critical levels. -/
theorem actual_green_level_area_zero
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hConn : IsPreconnected U)
    (o : OrbitSurface Γ) (ho : o ∈ U) (u : OrbitSurface Γ → ℝ)
    (hCont : ContinuousOn u (U \ {o})) (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (t : ℝ) : OrbitSurface.area Γ {q ∈ U \ {o} | u q = t} = 0 := by
  classical
  let O := U \ {o}
  let w := greenGradientNorm Γ U o u hHarmonic
  let B := {q ∈ O | u q = t}
  let R := {q ∈ O | 0 < w q}
  let C := B ∩ R
  let Z := {q ∈ O | w q = 0}
  let A := OrbitSurface.area Γ
  let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
  have hO : IsOpen O := hU.sdiff isClosed_singleton
  let u' := O.piecewise u (fun _ => 0)
  have hu' : Measurable u' := hCont.measurable_piecewise continuous_const.continuousOn hO.measurableSet
  have hEq : B = O ∩ u' ⁻¹' {t} := by
    ext q
    constructor
    · rintro ⟨hq,he⟩
      exact ⟨hq,by simpa [u',hq] using he⟩
    · rintro ⟨hq,he⟩
      exact ⟨hq,by simpa [u',hq] using he⟩
  have hBM : MeasurableSet B := hEq ▸ hO.measurableSet.inter (hu' (measurableSet_singleton _))
  have hRM : MeasurableSet R :=
    ((greenGradientNorm_continuousOn Γ U o u hHarmonic hU).isOpen_inter_preimage hO isOpen_Ioi).measurableSet
  have hCM : MeasurableSet C := hBM.inter hRM
  have hGeo := actual_green_coarea_on_noncritical Γ U hU o u hCont hHarmonic B hBM
    (fun _ => 1) measurable_const
  let F (s : ℝ) := ∫⁻ _q in C ∩ {q | u q = s}, (1 : ℝ≥0∞) ∂H
  have hF (s : ℝ) (hs : s ≠ t) : F s = 0 := by
    have hN : C ∩ {q | u q = s} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q hq =>
      hs ((hq.2 : u q = s).symm.trans hq.1.1.2)
    simp [F,hN]
  have hFae : F =ᵐ[volume] (0 : ℝ → ℝ≥0∞) := by
    have hN : ∀ᵐ s : ℝ ∂(volume : Measure ℝ), s ∉ ({t} : Set ℝ) :=
      ae_iff.mpr (by simp)
    filter_upwards [hN] with s hs
    exact hF s hs
  have hW : (∫⁻ q in C, ENNReal.ofReal (w q) ∂A) = 0 := by
    have h := hGeo.2
    simp only [mul_one] at h
    change (∫⁻ q in C, ENNReal.ofReal (w q) ∂A) = ∫⁻ s, F s at h
    rw [h, lintegral_congr_ae hFae]
    simp
  have hWae : ∀ᵐ q ∂A.restrict C, ENNReal.ofReal (w q) = 0 :=
    (lintegral_eq_zero_iff (greenGradientNorm_measurable Γ U hU o u hHarmonic).ennreal_ofReal).mp hW
  have hInner : C ⊆ {q | ¬ ENNReal.ofReal (w q) = 0} := fun q hq =>
    (ENNReal.ofReal_pos.mpr hq.2.2).ne'
  have hNull : A C = 0 := by
    have hT := measure_mono_null (μ := A.restrict C) hInner (ae_iff.mp hWae)
    rwa [Measure.restrict_apply hCM, inter_self] at hT
  have hZ : A Z = 0 := actual_green_critical_set_area_zero Γ U hU hConn o ho u hPole hHarmonic
  have hB : B ⊆ C ∪ Z := by
    intro q hq
    by_cases h : 0 < w q
    · exact Or.inl ⟨hq,hq.1,h⟩
    · exact Or.inr ⟨hq.1,(le_of_not_gt h).antisymm
        (greenGradientNorm_nonneg Γ U o u hHarmonic q)⟩
  exact measure_mono_null hB (measure_union_null hNull hZ)

/-- Exact physical volume coarea across arbitrary positive levels of a
connected original Green domain. Critical area and endpoint level area
vanish by the genuine local analyticity of the original Green function. -/
theorem actual_green_inverse_flux_slabs_exact
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hConn : IsPreconnected U)
    (hFinite : OrbitSurface.area Γ U ≠ ⊤)
    (o : OrbitSurface Γ) (ho : o ∈ U) (u : OrbitSurface Γ → ℝ)
    (hCont : ContinuousOn u (closure U \ {o}))
    (hBoundary : ∀ q ∈ frontier U, u q = 0) (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    let w := greenGradientNorm Γ U o u hHarmonic
    let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
    let I (t : ℝ) := ∫ q in frontier (positiveGreenSuperlevel U o u t), (w q)⁻¹ ∂H
    let v := greenSuperlevelArea Γ U o u
    IntervalIntegrable I volume a b ∧ (∫ t in a..b, I t) = v a - v b := by
  classical
  let O := U \ {o}
  let w := greenGradientNorm Γ U o u hHarmonic
  let A := OrbitSurface.area Γ
  let B := {q ∈ O | u q ∈ Ioo a b}
  let R := {q ∈ O | 0 < w q}
  let D (t : ℝ) := positiveGreenSuperlevel U o u t
  let Z := {q ∈ O | w q = 0}
  let L := {q ∈ O | u q = b}
  have hZ : A Z = 0 := actual_green_critical_set_area_zero Γ U hU hConn o ho u hPole hHarmonic
  have hL : A L = 0 := actual_green_level_area_zero Γ U hU hConn o ho u
    (hCont.mono (sdiff_subset_sdiff_left subset_closure)) hPole hHarmonic b
  have h := actual_green_inverse_flux_slabs_mass Γ U hU hFinite o ho u hCont hBoundary hPole
    hHarmonic a b ha hab
  dsimp only at h ⊢
  refine ⟨h.1, h.2.trans ?_⟩
  change (A (B ∩ R)).toReal = (A (D a)).toReal - (A (D b)).toReal
  have hK (t : ℝ) : D t ⊆ U := fun _ hq => hq.1
  have hFin (t : ℝ) : A (D t) ≠ ⊤ := ne_top_of_le_ne_top hFinite (measure_mono (hK t))
  have hDM : MeasurableSet (D b) := (positive_green_superlevel_open_and_closure U hU o ho u
    hCont hBoundary hPole b (ha.trans_le hab)).1.measurableSet
  have hSub : D b ⊆ D a := fun q hq => ⟨hq.1, hq.2.imp id (fun h => hab.trans_lt h)⟩
  have hSlab : B ∩ R ⊆ D a \ D b := by
    rintro q ⟨⟨hq, ht⟩, _⟩
    refine ⟨⟨hq.1, Or.inr ht.1⟩, ?_⟩
    rintro ⟨_, hpo | hb⟩
    · exact hq.2 hpo
    · exact ht.2.not_ge hb.le
  have hFull : D a \ D b ⊆ (B ∩ R) ∪ (Z ∪ L) := by
    rintro q ⟨hq,hqn⟩
    have hNe : q ≠ o := fun hq' => hqn ⟨hq.1,Or.inl hq'⟩
    have hqO : q ∈ O := ⟨hq.1,hNe⟩
    have hAqua : a < u q := hq.2.resolve_left hNe
    have hAqub : u q ≤ b := le_of_not_gt fun h => hqn ⟨hq.1,Or.inr h⟩
    by_cases hqw : 0 < w q
    · rcases hAqub.lt_or_eq with ht | ht
      · exact Or.inl ⟨⟨hqO,hAqua,ht⟩,hqO,hqw⟩
      · exact Or.inr (Or.inr ⟨hqO,ht⟩)
    · exact Or.inr (Or.inl ⟨hqO,(le_of_not_gt hqw).antisymm
        (greenGradientNorm_nonneg Γ U o u hHarmonic q)⟩)
  have hExact : A (B ∩ R) = A (D a \ D b) := by
    refine (measure_mono hSlab).antisymm ((measure_mono hFull).trans ((measure_union_le _ _).trans ?_))
    rw [measure_union_null hZ hL, add_zero]
  rw [hExact, measure_sdiff hSub hDM.nullMeasurableSet (hFin b),
    ENNReal.toReal_sub_of_le (measure_mono hSub) (hFin a)]

/-- The exact derivative of the original physical superlevel area at
almost every positive level, across the actual critical values. -/
theorem actual_green_superlevel_area_ae_derivative
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hConn : IsPreconnected U)
    (hFinite : OrbitSurface.area Γ U ≠ ⊤)
    (o : OrbitSurface Γ) (ho : o ∈ U) (u : OrbitSurface Γ → ℝ)
    (hCont : ContinuousOn u (closure U \ {o}))
    (hBoundary : ∀ q ∈ frontier U, u q = 0) (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ)) :
    let w := greenGradientNorm Γ U o u hHarmonic
    let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
    let I (t : ℝ) := ∫ q in frontier (positiveGreenSuperlevel U o u t), (w q)⁻¹ ∂H
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0),
      HasDerivAt (greenSuperlevelArea Γ U o u) (-(I t)) t := by
  let v := greenSuperlevelArea Γ U o u
  have h a b ha hab := actual_green_inverse_flux_slabs_exact Γ U hU hConn hFinite o ho u hCont
    hBoundary hPole hHarmonic a b ha hab
  exact ae_derivative_of_positive_slab_identity v _
    (fun a b ha hab => (h a b ha hab).1) (fun a b ha hab => (h a b ha hab).2.symm)

/-- The literal (X.7) area estimate for the actual finite-domain Green
function, from its distributional unit source and the original anchored
large-area isoperimetric inequality. -/
theorem actual_green_superlevel_bound_of_unit_source
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) [PreconnectedSpace U]
    (hU : IsOpen U) (hCompact : IsCompact (closure U))
    (o : OrbitSurface Γ) (ho : o ∈ U) (u : OrbitSurface Γ → ℝ)
    (hCont : ContinuousOn u (closure U \ {o}))
    (hBoundary : ∀ q ∈ frontier U, u q = 0) (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (hUnit : HasGreenUnitSource Γ U o u hHarmonic)
    (V κ : ℝ) (hV : 0 < V) (hκ : 0 < κ)
    (hIso : ∀ D : Set (OrbitSurface Γ), IsOpen D → IsConnected D → IsCompact (closure D) → o ∈ D →
      HasNativeSmoothBoundary Γ D → V ≤ (OrbitSurface.area Γ D).toReal →
      κ * (OrbitSurface.area Γ D).toReal ≤ (Measure.hausdorffMeasure 1 (frontier D)).toReal) :
    ∀ t, 0 < t → greenSuperlevelArea Γ U o u t ≤ max V (κ ^ 2 * t)⁻¹ := by
  have hFinite : OrbitSurface.area Γ U ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hCompact.measure_lt_top).ne
  have hF a b ha hab := actual_green_unit_flux_slabs Γ U hU hCompact o ho u hCont
    hBoundary hPole hHarmonic hUnit a b ha hab
  have hConn : IsPreconnected U := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have hI a b ha hab := actual_green_inverse_flux_slabs_exact Γ U hU hConn hFinite o ho u hCont
    hBoundary hPole hHarmonic a b ha hab
  exact actual_green_superlevel_bound_of_slab_inequalities Γ U o u hU hCompact hFinite ho hCont hBoundary
    hPole hHarmonic V κ hV hκ hIso (fun a b ha hab => (hF a b ha hab).1)
    (fun a b ha hab => (hF a b ha hab).2) (fun a b ha hab => (hI a b ha hab).1)
    (fun a b ha hab => (hI a b ha hab).2.le)

end WP.V5.Local.ConformalWitness.AnchoredHull
