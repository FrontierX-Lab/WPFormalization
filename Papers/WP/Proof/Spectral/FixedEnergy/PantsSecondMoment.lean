import Papers.WP.Proof.Spectral.FixedEnergy.IntersectingWaistMean
import Papers.WP.Proof.Spectral.FixedEnergy.PantsMomentDecomposition
import Papers.WP.Proof.Spectral.FixedEnergy.PantsDiagonalMoment

/-! The actual second pants moment and the (L^2) step in (V.3). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w z

namespace WP.V5.Stage1.FixedEnergy

open Set Filter MeasureTheory WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.RandomGeometry WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicCusps
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Critical.DisjointPants WP.V5.Stage1.PantsEnergy WP.V5.Stage1.LocalizedLowerCount
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Spectral.FunnelEnergyProof
open scoped ENNReal Asymptotics Classical BigOperators _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (MI : MirzakhaniIntegration G H T)
  {SB : SourceBundle A AC.complete_domain} (W₀ : ClassicalWPSource SB)
  (S₀ : ClassicalBorderedSlices W₀)
  (BG : ∀ (B₀ : BorderedGeometry.{u,w}) (R : BoundaryRealization B₀),
    (intrinsicInterior B₀).Nonempty → PrimitiveBoundaryClassics B₀ R ∧
      Nonempty (BorderedLoopStraighteningClassics B₀ R) ∧
      Nonempty (BorderedPeripheralClassics B₀ R))
  (n : ℕ → ℕ)
  (b : ∀ g (Y : G.Moduli g (n g) (fun _ => 0)),
    Fin (n g) ≃ ParabolicCuspClass (chosenSourceLift (A.model g (n g) Y).surface).group)
  (hLabels : ∀ g hs, SourceLabelsAgree A AC.complete_domain (b g) W₀ hs)
  (hn : Tendsto n atTop atTop)
  (hd : Tendsto (fun g => (n g : ℝ) / g) atTop (𝓝 0))
  (hfast : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt (g : ℝ)) atTop atTop)

include hfast in
private theorem pants_scale_atTop :
    Tendsto (fun g : ℕ => (n g : ℝ) ^ 2 / g) atTop atTop := by
  have h := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp hfast
  apply h.congr'
  filter_upwards [] with g
  dsimp only [Function.comp_apply]
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

include Cuts S₀ BG hLabels hn hd hfast in
private theorem normalized_pants_intersection_zero (L : ℝ) (hL : 0 ≤ L) :
    Tendsto (fun g => (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      (Nat.card (IntersectingPantsPair T X L) : ℝ≥0∞) ∂wpProbability G g (n g)) /
        ENNReal.ofReal (((n g : ℝ) ^ 2 / g) ^ 2)) atTop (𝓝 0) := by
  let d (g : ℕ) : ℝ := (n g : ℝ)^2 / g
  let e (g : ℕ) := ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
    (Nat.card (IntersectingPantsPair T X L) : ℝ≥0∞) ∂wpProbability G g (n g)
  have hD : Tendsto d atTop atTop := pants_scale_atTop n hfast
  obtain ⟨hfinite,hRate⟩ := sublinear_intersecting_pants_expected_count_isLittleO
    A T AC Cuts W₀ S₀ BG (fun g : ℕ => g) n tendsto_id hn hd b hLabels L hL
  change (∀ᶠ g in atTop, e g ≠ ⊤) at hfinite
  change (fun g => (e g).toReal) =o[atTop] d at hRate
  have h₁ : Tendsto (fun g => (e g).toReal / d g) atTop (𝓝 0) :=
    hRate.tendsto_div_nhds_zero
  have h₂ : Tendsto (fun g => (e g).toReal / d g ^ 2) atTop (𝓝 0) := by
    have h := h₁.mul (tendsto_inv_atTop_zero.comp hD)
    simpa only [Function.comp_apply, zero_mul, div_eq_mul_inv, pow_two, mul_inv_rev, mul_assoc] using h
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h₂
  rw [ENNReal.ofReal_zero] at h
  refine h.congr' ?_
  filter_upwards [hfinite,hD.eventually_ge_atTop 1] with g hg hdg
  rw [Function.comp_apply, ENNReal.ofReal_div_of_pos (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hdg)),
    ENNReal.ofReal_toReal hg]

include Cuts S₀ MI BG hLabels hn hd hfast in
/-- The second raw moment of the full physical waist catalogue normalized
by the square of the microscopic scale. -/
theorem sublinear_pants_waist_second_moment (L : ℝ) (hL : 0 ≤ L) :
    Tendsto (fun g => (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      (H.pantsCount X L : ℝ≥0∞) ^ 2 ∂wpProbability G g (n g)) /
        ENNReal.ofReal (((n g : ℝ) ^ 2 / g) ^ 2)) atTop
      (𝓝 (ENNReal.ofReal ((∫ s in Ioc 0 L, Real.sinh (s/2) / (8 * Real.pi ^ 2)) ^ 2))) := by
  have hDiag := sublinear_pants_waist_diagonal_zero T MI n hn hd hfast L hL
  have hDisj := sublinear_disjoint_waist_moments T MI n hn hd 2 (fun _ => Ioc 0 L)
    (fun _ => measurableSet_Ioc) L hL (fun _ _ hs => ⟨hs.1.le,hs.2⟩)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hDisj
  have hInter := normalized_pants_intersection_zero A T AC Cuts W₀ S₀ BG n b hLabels hn hd hfast L hL
  have h := (hDiag.add hDisj).add hInter
  simp only [zero_add,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with g hg
  have hPoint (X : G.Moduli g (n g) (fun _ => 0)) :
      (H.pantsCount X L : ℝ≥0∞) ^ 2 =
        ((H.pantsCount X L : ℝ≥0∞) + windowCount T X L (fun _ : Fin 2 => Ioc 0 L)) +
          Nat.card (IntersectingPantsPair T X L) := by
    exact_mod_cast pants_waist_count_sq_decomposition A T AC X L
  let N (X : G.Moduli g (n g) (fun _ => 0)) : ℝ≥0∞ := H.pantsCount X L
  let D (X : G.Moduli g (n g) (fun _ => 0)) : ℝ≥0∞ :=
    windowCount T X L (fun _ : Fin 2 => Ioc 0 L)
  let J (X : G.Moduli g (n g) (fun _ => 0)) : ℝ≥0∞ :=
    Nat.card (IntersectingPantsPair T X L)
  let p := wpProbability G g (n g)
  let q := ENNReal.ofReal (((n g : ℝ) ^ 2 / g) ^ 2)
  have hN : Measurable N := (measurable_of_countable (fun a : ℕ => (a : ℝ≥0∞))).comp
    (H.measurable_pantsCount (g:=g) (n:=n g) L)
  have hDM : Measurable D := windowCount_measurable T MI hg (n:=n g) (r:=2) (by decide)
    L (fun _ => Ioc 0 L) (fun _ => measurableSet_Ioc) (fun _ _ hs => ⟨hs.1.le,hs.2⟩)
  change (∫⁻ X, N X ∂p)/q + (∫⁻ X, D X ∂p)/q + (∫⁻ X, J X ∂p)/q =
    (∫⁻ X, N X^2 ∂p)/q
  have hSum : (∫⁻ X, N X^2 ∂p) = (∫⁻ X, N X ∂p) + (∫⁻ X, D X ∂p) + (∫⁻ X, J X ∂p) := calc
    _ = ∫⁻ X, (N + D) X + J X ∂p := lintegral_congr hPoint
    _ = (∫⁻ X, (N + D) X ∂p) + (∫⁻ X, J X ∂p) := lintegral_add_left (hN.add hDM) J
    _ = _ := congrArg (· + (∫⁻ X, J X ∂p)) (lintegral_add_left (μ:=p) hN D)
  rw [hSum]
  simp only [div_eq_mul_inv,add_mul]


include hfast in
theorem real_normalized_pants_moment (L : ℝ) (r : ℕ) (α : ℝ) (hα : 0 ≤ α)
    (h : Tendsto (fun g => (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      (H.pantsCount X L : ℝ≥0∞) ^ r ∂wpProbability G g (n g)) /
      ENNReal.ofReal (((n g : ℝ) ^ 2 / g) ^ r)) atTop (𝓝 (ENNReal.ofReal α))) :
    (Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      ((H.pantsCount X L : ℝ) / ((n g : ℝ) ^ 2 / g)) ^ r ∂wpProbability G g (n g))
      atTop (𝓝 α)) ∧
    (∀ᶠ g in atTop, Integrable (fun X : G.Moduli g (n g) (fun _ => 0) =>
      ((H.pantsCount X L : ℝ) / ((n g : ℝ) ^ 2 / g)) ^ r) (wpProbability G g (n g))) := by
  let d (g : ℕ) : ℝ := (n g : ℝ) ^ 2 / g
  let q (g : ℕ) := (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
    (H.pantsCount X L : ℝ≥0∞) ^ r ∂wpProbability G g (n g))
  have hMeas (g : ℕ) : Measurable (fun X : G.Moduli g (n g) (fun _ => 0) =>
      (H.pantsCount X L : ℝ)) :=
    (measurable_of_countable (fun a : ℕ => (a : ℝ))).comp (H.measurable_pantsCount L)
  have hRaw (g : ℕ) :
      (∫ X : G.Moduli g (n g) (fun _ => 0),
        (H.pantsCount X L : ℝ) ^ r ∂wpProbability G g (n g)) = (q g).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun _ => pow_nonneg (Nat.cast_nonneg _) _))
      ((hMeas g).pow_const r).aestronglyMeasurable]
    simp only [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, q]
  have hpos : ∀ᶠ g in atTop, 0 < d g :=
    (pants_scale_atTop n hfast).eventually (eventually_gt_atTop 0)
  constructor
  · have hReal := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
    rw [ENNReal.toReal_ofReal hα] at hReal
    refine hReal.congr' ?_
    filter_upwards [hpos] with g hg
    change (q g / ENNReal.ofReal (d g ^ r)).toReal =
      ∫ X : G.Moduli g (n g) (fun _ => 0),
        ((H.pantsCount X L : ℝ) / d g) ^ r ∂wpProbability G g (n g)
    simp only [div_pow, integral_div, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (pow_nonneg hg.le r), hRaw]
  · have hFin := h.eventually (gt_mem_nhds (ENNReal.ofReal_lt_top (r:=α)))
    filter_upwards [hFin,hpos] with g hQ hg
    change q g / ENNReal.ofReal (d g ^ r) < ⊤ at hQ
    have hQ' : q g ≠ ⊤ := by
      intro ht
      rw [ht, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at hQ
      exact (not_lt_of_ge le_rfl) hQ
    have hPow : Integrable (fun X : G.Moduli g (n g) (fun _ => 0) =>
        (H.pantsCount X L : ℝ) ^ r) (wpProbability G g (n g)) := by
      apply (integrable_toReal_of_lintegral_ne_top
        (((measurable_of_countable (fun a : ℕ => (a : ℝ≥0∞))).comp
          (H.measurable_pantsCount (g:=g) (n:=n g) L)).pow_const r).aemeasurable hQ').congr
      exact ae_of_all _ (fun _ => by
        simp only [Function.comp_apply, ENNReal.toReal_pow, ENNReal.toReal_natCast])
    change Integrable (fun X : G.Moduli g (n g) (fun _ => 0) =>
      ((H.pantsCount X L : ℝ) / d g) ^ r) (wpProbability G g (n g))
    simp_rw [div_pow]
    exact hPow.div_const (d g ^ r)

include Cuts S₀ MI BG hLabels hn hd hfast in
/-- Counts of genuine two-cusp waists in the physical prefix converge in
(L^2) after normalization by (n^2/g). -/
theorem sublinear_pants_waist_count_L2 (L : ℝ) (hL : 0 ≤ L) :
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      ((H.pantsCount X L : ℝ) / ((n g : ℝ) ^ 2 / g) -
        (∫ s in Ioc 0 L, Real.sinh (s/2) / (8 * Real.pi ^ 2))) ^ 2
        ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  let μ := ∫ s in Ioc 0 L, Real.sinh (s / 2) / (8 * Real.pi ^ 2)
  let Y (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) : ℝ :=
    (H.pantsCount X L : ℝ) / ((n g : ℝ) ^ 2 / g)
  have hμ : 0 ≤ μ := setIntegral_nonneg measurableSet_Ioc (fun s hs =>
    div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith [hs.1])) (by positivity))
  have hFirst := sublinear_pants_waist_mean T MI n hn hd L hL
  obtain ⟨h₁,hI₁⟩ := real_normalized_pants_moment n hfast L 1 μ hμ (by
    simpa only [pow_one] using hFirst)
  obtain ⟨h₂,hI₂⟩ := real_normalized_pants_moment n hfast L 2 (μ^2) (sq_nonneg μ)
    (sublinear_pants_waist_second_moment A T AC Cuts MI W₀ S₀ BG n b hLabels hn hd hfast L hL)
  simp only [pow_one] at h₁ hI₁
  have hVar := (h₂.sub ((tendsto_const_nhds (x := 2 * μ)).mul h₁)).add
    (tendsto_const_nhds (x := μ ^ 2))
  rw [show μ ^ 2 - 2 * μ * μ + μ ^ 2 = 0 by ring] at hVar
  refine hVar.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ),hI₁,hI₂] with g hg hi₁ hi₂
  let _ := probability_all_cusps G g (n g) hg
  change Integrable (Y g) _ at hi₁
  change Integrable (fun X => Y g X ^ 2) _ at hi₂
  change (∫ X, Y g X ^ 2 ∂wpProbability G g (n g)) -
    2 * μ * (∫ X, Y g X ∂wpProbability G g (n g)) + μ ^ 2 =
      ∫ X, (Y g X - μ) ^ 2 ∂wpProbability G g (n g)
  simp_rw [show ∀ X, (Y g X - μ)^2 = (Y g X)^2 - 2 * μ * Y g X + μ^2 by
    intro X
    ring]
  change _ = ∫ X, ((fun X => Y g X ^ 2 - 2 * μ * Y g X) X) +
    ((fun _ => μ ^ 2) X) ∂wpProbability G g (n g)
  rw [integral_add (f := fun X => Y g X ^ 2 - 2 * μ * Y g X) (g := fun _ => μ ^ 2)
    (hi₂.sub (hi₁.const_mul (2 * μ))) (integrable_const _),
    integral_sub (f := fun X => Y g X ^ 2) (g := fun X => 2 * μ * Y g X)
      hi₂ (hi₁.const_mul (2 * μ)), integral_const_mul, integral_const]
  simp [Measure.real_def]

include Cuts S₀ MI BG hLabels hn hd hfast in
/-- Equation (V.3) on the actual WP surfaces: normalized physical
two-cusp pants counts below a fixed energy converge in quadratic mean
to the same spectral intensity from (19.1). -/
theorem sublinear_pants_energy_count_L2 (F : ActualFunnelFamily) (t : ActualOperator.LowEnergy) :
    Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      ((pantsEnergyCount H X t.val : ℝ) / ((n g : ℝ) ^ 2 / g) -
        (fixedEnergyLimitMeasure F (Iic t)).toReal) ^ 2
      ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  let L : ℝ := (energyHomeomorph.symm t : ℝ)
  have hμ : 0 ≤ ∫ s in Ioc 0 L, Real.sinh (s / 2) / (8 * Real.pi ^ 2) :=
    setIntegral_nonneg measurableSet_Ioc (fun s hs =>
      div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith [hs.1])) (by positivity))
  have hCount {g m : ℕ} (X : G.Moduli g m (fun _ => 0)) :
      (pantsEnergyCount H X t.val : ℝ) = (H.pantsCount X L : ℝ) := by
    have h := (pantsEnergyPointMeasure_count H X t).symm.trans
      (pantsEnergyPointMeasure_prefix H X t)
    exact_mod_cast h
  rw [fixedEnergyLimitMeasure_prefix, ENNReal.toReal_ofReal hμ]
  simp_rw [hCount]
  exact sublinear_pants_waist_count_L2 A T AC Cuts MI W₀ S₀ BG n b hLabels hn hd hfast L
    (energyHomeomorph.symm t).property

end WP.V5.Stage1.FixedEnergy
