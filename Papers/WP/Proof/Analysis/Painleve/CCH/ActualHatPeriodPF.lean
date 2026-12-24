import Papers.WP.Proof.Analysis.Painleve.CCH.ActualHatContourLift
import Papers.WP.Proof.Analysis.Painleve.CCH.Note9FullPeriodsPF

/-! The literal hat period: compact parameter differentiation and native PF
primitive cancellation on the same eight-piece closed lift. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveActualHat
open Complex Set Filter Metric MeasureTheory PainleveNativeElliptic PainleveNativeLowerContour
open PainleveNote9FullDomain PainleveNativeContourVariation PainleveBorel
open scoped Topology

def hatPiecePeriod (i : Fin 8) (s : ℂ) : ℂ :=
  ∫ p : ℝ in (0 : ℝ)..1, hatRoot i s p * hatVelocity i
def hatPieceReciprocal (i : Fin 8) (s : ℂ) : ℂ :=
  ∫ p : ℝ in (0 : ℝ)..1, hatVelocity i / hatRoot i s p
def hatPieceCubicMoment (i : Fin 8) (s : ℂ) : ℂ :=
  ∫ p : ℝ in (0 : ℝ)..1, hatVelocity i / hatRoot i s p ^ 3

def actualHatPeriod (s : ℂ) : ℂ := ∑ i : Fin 8, hatPiecePeriod i s
def actualHatReciprocal (s : ℂ) : ℂ := ∑ i : Fin 8, hatPieceReciprocal i s
def actualHatCubicMoment (s : ℂ) : ℂ := ∑ i : Fin 8, hatPieceCubicMoment i s

lemma hatRoot_continuousOn (i : Fin 8) {s : ℂ} (hs : s ∈ note9FullDomain) :
    ContinuousOn (hatRoot i s) (Icc (0 : ℝ) 1) := by
  exact fun p hp => (hatRoot_time_hasDerivAt i hs hp).continuousAt.continuousWithinAt

lemma hatPiecePeriod_integrable (i : Fin 8) {s : ℂ} (hs : s ∈ note9FullDomain) :
    IntervalIntegrable (fun p => hatRoot i s p * hatVelocity i) volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    ((hatRoot_continuousOn i hs).mul continuousOn_const)

lemma hatPieceMoment_integrable (n : ℕ) (i : Fin 8) {s : ℂ} (hs : s ∈ note9FullDomain) :
    IntervalIntegrable (fun p => hatVelocity i / hatRoot i s p ^ n) volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    (continuousOn_const.div ((hatRoot_continuousOn i hs).pow n)
      (fun p hp => pow_ne_zero n (hatRoot_ne_zero i hs hp)))

lemma hatPiecePeriod_hasDerivAt (i : Fin 8) {s : ℂ} (hs : s ∈ note9FullDomain) :
    HasDerivAt (hatPiecePeriod i) (hatPieceReciprocal i s / 2) s := by
  let F : ℂ → ℝ → ℂ := fun q p => hatRoot i q p * hatVelocity i
  let F' : ℂ → ℝ → ℂ := fun q p => (1 / 2 : ℂ) *
    (hatVelocity i / hatRoot i q p)
  have hV : Continuous (fun v : ℂ × ℝ => hatVelocity i) :=
    ((continuous_const : Continuous (fun _ : ℝ => hatVelocity i))).comp continuous_snd
  have hF : ContinuousOn (fun v : ℂ × ℝ => F v.1 v.2)
      (note9FullDomain ×ˢ Icc (0 : ℝ) 1) :=
    (hatRoot_joint_continuous i).mul hV.continuousOn
  have hF' : ContinuousOn (fun v : ℂ × ℝ => F' v.1 v.2)
      (note9FullDomain ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (hV.continuousOn.div (hatRoot_joint_continuous i)
      (fun v hv => hatRoot_ne_zero i hv.1 hv.2))
  have hd (q : ℂ) (hq : q ∈ note9FullDomain) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun w => F w p) (F' q p) q := by
    have hh := (hatRoot_parameter_hasDerivAt i hq hp).mul_const (hatVelocity i)
    convert hh using 1
    dsimp only [F']
    field_simp [hatRoot_ne_zero i hq hp]
  have hi := hasDerivAt_unitInterval_integral_of_continuousOn note9FullDomain_open hF hF' hd hs
  convert hi using 1
  · rfl
  · simp only [F', intervalIntegral.integral_const_mul, hatPieceReciprocal]
    ring

lemma hatPieceReciprocal_hasDerivAt (i : Fin 8) {s : ℂ} (hs : s ∈ note9FullDomain) :
    HasDerivAt (hatPieceReciprocal i) (-hatPieceCubicMoment i s / 2) s := by
  let F : ℂ → ℝ → ℂ := fun q p => hatVelocity i / hatRoot i q p
  let F' : ℂ → ℝ → ℂ := fun q p => (-1 / 2 : ℂ) *
    (hatVelocity i / hatRoot i q p ^ 3)
  have hV : Continuous (fun v : ℂ × ℝ => hatVelocity i) :=
    ((continuous_const : Continuous (fun _ : ℝ => hatVelocity i))).comp continuous_snd
  have hF : ContinuousOn (fun v : ℂ × ℝ => F v.1 v.2)
      (note9FullDomain ×ˢ Icc (0 : ℝ) 1) :=
    hV.continuousOn.div (hatRoot_joint_continuous i)
      (fun v hv => hatRoot_ne_zero i hv.1 hv.2)
  have hF' : ContinuousOn (fun v : ℂ × ℝ => F' v.1 v.2)
      (note9FullDomain ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (hV.continuousOn.div ((hatRoot_joint_continuous i).pow 3)
      (fun v hv => pow_ne_zero 3 (hatRoot_ne_zero i hv.1 hv.2)))
  have hd (q : ℂ) (hq : q ∈ note9FullDomain) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun w => F w p) (F' q p) q := by
    have hh := (hatRoot_parameter_hasDerivAt i hq hp).inv
      (hatRoot_ne_zero i hq hp)
    have hh' := hh.const_mul (hatVelocity i)
    convert hh' using 1
    · funext w
      dsimp [F]
      ring
    · dsimp [F']
      field_simp [hatRoot_ne_zero i hq hp]
  have hi := hasDerivAt_unitInterval_integral_of_continuousOn note9FullDomain_open hF hF' hd hs
  convert hi using 1
  · rfl
  · simp only [F', intervalIntegral.integral_const_mul, hatPieceCubicMoment]
    ring

def hatPiecePFPrimitive (i : Fin 8) (s : ℂ) (p : ℝ) : ℂ :=
  nativeRho s * nativePFPolynomial (hatCoordinate i p) s / hatRoot i s p

lemma fullDomain_bad_parameters {s : ℂ} (hs : s ∈ note9FullDomain) : s ≠ 0 ∧ s ≠ -4 / 3 := by
  constructor <;> intro he <;> have hi := hs.1
  · rw [he] at hi
    norm_num at hi
  · rw [he] at hi
    norm_num at hi

lemma hatPiecePFPrimitive_hasDerivAt (i : Fin 8) {s : ℂ} (hs : s ∈ note9FullDomain)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (hatPiecePFPrimitive i s)
      ((1 / hatRoot i s p ^ 3 - nativeRho s * hatRoot i s p) *
        hatVelocity i) p := by
  let u := hatCoordinate i p
  let r := hatRoot i s p
  let g := hatVelocity i
  let d := (u ^ 2 + 2 * u) / (2 * r)
  have hn : r ≠ 0 := hatRoot_ne_zero i hs hp
  have ht : 2 * r * d = u ^ 2 + 2 * u := by dsimp [d]; field_simp [hn]
  have hb := fullDomain_bad_parameters hs
  have htan := nativePF_tangent_identity u s r d hb.1 hb.2 hn (hatRoot_square i s p) ht
  have hP := (nativePFPolynomial_hasDerivAt u s).comp p (hatCoordinate_hasDerivAt i p)
  have hR := hatRoot_time_hasDerivAt i hs hp
  have hh := (hP.const_mul (nativeRho s)).div hR hn
  change HasDerivAt (hatPiecePFPrimitive i s)
    ((nativeRho s * (nativePFPolynomialU u s * g) * r -
      nativeRho s * nativePFPolynomial u s * ((u ^ 2 + 2 * u) * g / (2 * r))) / r ^ 2) p at hh
  convert hh using 1
  calc
    _ = (nativeRho s * (nativePFPolynomialU u s * r - nativePFPolynomial u s * d) /
        r ^ 2) * g := by rw [htan]
    _ = _ := by dsimp [d]; field_simp [hn]

lemma hatPiecePFPrimitive_integral (i : Fin 8) {s : ℂ} (hs : s ∈ note9FullDomain) :
    hatPieceCubicMoment i s - nativeRho s * hatPiecePeriod i s =
      hatPiecePFPrimitive i s 1 - hatPiecePFPrimitive i s 0 := by
  have hr := hatRoot_continuousOn i hs
  have hV : ContinuousOn (fun _ : ℝ => hatVelocity i) (Icc (0 : ℝ) 1) :=
    ((continuous_const : Continuous (fun _ : ℝ => hatVelocity i))).continuousOn
  have hc : ContinuousOn (fun p => (1 / hatRoot i s p ^ 3 -
      nativeRho s * hatRoot i s p) * hatVelocity i) (Icc (0 : ℝ) 1) :=
    ((continuousOn_const.div (hr.pow 3) (fun p hp => pow_ne_zero 3
      (hatRoot_ne_zero i hs hp))).sub (continuousOn_const.mul hr)).mul hV
  have hP : Continuous (fun p => nativePFPolynomial (hatCoordinate i p) s) := by
    unfold nativePFPolynomial
    have hu := hatCoordinate_continuous i
    fun_prop
  have hB : ContinuousOn (hatPiecePFPrimitive i s) (Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul hP.continuousOn).div hr (fun p hp => hatRoot_ne_zero i hs hp)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hB
    (fun p hp => hatPiecePFPrimitive_hasDerivAt i hs ⟨hp.1.le, hp.2.le⟩)
    (hc.intervalIntegrable_of_Icc (by norm_num))
  have he : (fun p : ℝ => (1 / hatRoot i s p ^ 3 - nativeRho s * hatRoot i s p) *
      hatVelocity i) = (fun p : ℝ => hatVelocity i / hatRoot i s p ^ 3 -
        nativeRho s * (hatRoot i s p * hatVelocity i)) := by funext p; ring
  rw [he, intervalIntegral.integral_sub (hatPieceMoment_integrable 3 i hs)
    ((hatPiecePeriod_integrable i hs).const_mul (nativeRho s)),
    intervalIntegral.integral_const_mul] at hFTC
  exact hFTC

lemma actualHatCubicMoment_eq {s : ℂ} (hs : s ∈ note9FullDomain) :
    actualHatCubicMoment s = nativeRho s * actualHatPeriod s := by
  have he := hat_endpoint_sum_zero hs (fun u r => nativeRho s * nativePFPolynomial u s / r)
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 8))) rfl
    (fun i _ => hatPiecePFPrimitive_integral i hs)
  change (∑ i : Fin 8, (hatPieceCubicMoment i s - nativeRho s * hatPiecePeriod i s)) =
    ∑ i : Fin 8, (hatPiecePFPrimitive i s 1 - hatPiecePFPrimitive i s 0) at hsum
  rw [show (∑ i : Fin 8, (hatPiecePFPrimitive i s 1 - hatPiecePFPrimitive i s 0)) = 0
    from he, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  exact sub_eq_zero.mp hsum

lemma actualHatPeriod_hasDerivAt {s : ℂ} (hs : s ∈ note9FullDomain) :
    HasDerivAt actualHatPeriod (actualHatReciprocal s / 2) s := by
  have hh := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 8)))
    (fun i _ => hatPiecePeriod_hasDerivAt i hs)
  convert hh using 1
  · funext q
    simp only [actualHatPeriod, Finset.sum_apply]
  · simp only [actualHatReciprocal, Finset.sum_div]

lemma actualHatReciprocal_hasDerivAt {s : ℂ} (hs : s ∈ note9FullDomain) :
    HasDerivAt actualHatReciprocal (-actualHatCubicMoment s / 2) s := by
  have hh := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 8)))
    (fun i _ => hatPieceReciprocal_hasDerivAt i hs)
  convert hh using 1
  · funext q
    simp only [actualHatReciprocal, Finset.sum_apply]
  · change -(∑ i : Fin 8, hatPieceCubicMoment i s) / 2 =
      ∑ i : Fin 8, -hatPieceCubicMoment i s / 2
    rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- The actual Corollary 10(ii) period is analytic throughout the fixed original disk. -/
theorem actualHatPeriod_analytic : AnalyticOnNhd ℂ actualHatPeriod note9FullDomain :=
  DifferentiableOn.analyticOnNhd (fun _ hs =>
    (actualHatPeriod_hasDerivAt hs).differentiableAt.differentiableWithinAt)
      note9FullDomain_open

theorem actualHatReciprocal_analytic : AnalyticOnNhd ℂ actualHatReciprocal note9FullDomain :=
  DifferentiableOn.analyticOnNhd (fun _ hs =>
    (actualHatReciprocal_hasDerivAt hs).differentiableAt.differentiableWithinAt)
      note9FullDomain_open

theorem actualHatPeriod_picard_fuchs {s : ℂ} (hs : s ∈ note9FullDomain) :
    deriv (deriv actualHatPeriod) s +
      (5 / (12 * s * (3 * s + 4))) * actualHatPeriod s = 0 := by
  have hL := (actualHatReciprocal_hasDerivAt hs).div_const 2
  have he : deriv actualHatPeriod =ᶠ[𝓝 s]
      fun q => actualHatReciprocal q / 2 := by
    filter_upwards [note9FullDomain_open.mem_nhds hs] with q hq
    exact (actualHatPeriod_hasDerivAt hq).deriv
  rw [(hL.congr_of_eventuallyEq he).deriv, actualHatCubicMoment_eq hs]
  unfold nativeRho
  field_simp
  ring

end WP.Analysis.PainleveActualHat
