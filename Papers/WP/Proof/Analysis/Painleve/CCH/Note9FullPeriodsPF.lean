import Papers.WP.Proof.Analysis.Painleve.CCH.Note9FullLiftJets

/-! Actual compact parameter integration and the true finite primitive cancellation on D+21/4. -/
noncomputable section
namespace WP.Analysis.PainleveNote9FullDomain
open Complex Set Filter Metric MeasureTheory PainleveNativeElliptic PainleveNativeLowerContour
open PainleveNativeExpandedLower PainleveNativeNote9Graph PainleveNativeContourVariation
open PainleveBorel
open scoped Topology

def fullPiecePeriod (i : Fin 7) (s : ℂ) : ℂ :=
  ∫ p : ℝ in (0 : ℝ)..1, fullPieceRoot i s p * fullPieceVelocity i p
def fullPieceReciprocal (i : Fin 7) (s : ℂ) : ℂ :=
  ∫ p : ℝ in (0 : ℝ)..1, fullPieceVelocity i p / fullPieceRoot i s p
def fullPieceCubicMoment (i : Fin 7) (s : ℂ) : ℂ :=
  ∫ p : ℝ in (0 : ℝ)..1, fullPieceVelocity i p / fullPieceRoot i s p ^ 3

def fullLiteralPeriod (s : ℂ) : ℂ := ∑ i : Fin 7, fullPiecePeriod i s
def fullLiteralReciprocal (s : ℂ) : ℂ := ∑ i : Fin 7, fullPieceReciprocal i s
def fullLiteralCubicMoment (s : ℂ) : ℂ := ∑ i : Fin 7, fullPieceCubicMoment i s

lemma fullLiteralPeriod_eq (s : ℂ) : fullLiteralPeriod s = nativeNote9CWPeriod s := by
  rw [note9_cyclic_base_J]
  unfold fullLiteralPeriod note9FullPeriod note9TopPeriod
  rw [Fin.sum_univ_castSucc]
  simp only [fullPiecePeriod, fullPieceRoot_cast, fullPieceVelocity_cast, fullPieceRoot_last,
    fullPieceVelocity_last, note9Form, expandedForm, expandedRoot, Bool.false_eq_true, ite_false,
    ite_true]

lemma fullLiteralReciprocal_eq (s : ℂ) :
    fullLiteralReciprocal s = nativeNote9CWReciprocalPeriod s := by
  rw [note9_cyclic_base_L]
  unfold fullLiteralReciprocal note9FullPeriod note9TopPeriod
  rw [Fin.sum_univ_castSucc]
  simp only [fullPieceReciprocal, fullPieceRoot_cast, fullPieceVelocity_cast, fullPieceRoot_last,
    fullPieceVelocity_last, note9Form, expandedForm, expandedRoot, ite_true]

lemma fullPieceCoordinate_continuous (i : Fin 7) : Continuous (fullPieceCoordinate i) :=
  continuous_iff_continuousAt.mpr fun p => (fullPieceCoordinate_hasDerivAt i p).continuousAt

lemma fullPieceRoot_continuousOn (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain) :
    ContinuousOn (fullPieceRoot i s) (Icc (0 : ℝ) 1) := by
  exact fun p hp => (fullPieceRoot_time_hasDerivAt i hs hp).continuousAt.continuousWithinAt

lemma fullPiecePeriod_integrable (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain) :
    IntervalIntegrable (fun p => fullPieceRoot i s p * fullPieceVelocity i p) volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    ((fullPieceRoot_continuousOn i hs).mul (fullPieceVelocity_continuous i).continuousOn)

lemma fullPieceMoment_integrable (n : ℕ) (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain) :
    IntervalIntegrable (fun p => fullPieceVelocity i p / fullPieceRoot i s p ^ n) volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    ((fullPieceVelocity_continuous i).continuousOn.div ((fullPieceRoot_continuousOn i hs).pow n)
      (fun p hp => pow_ne_zero n (fullPieceRoot_ne_zero i hs hp)))

lemma fullPiecePeriod_hasDerivAt (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain) :
    HasDerivAt (fullPiecePeriod i) (fullPieceReciprocal i s / 2) s := by
  let F : ℂ → ℝ → ℂ := fun q p => fullPieceRoot i q p * fullPieceVelocity i p
  let F' : ℂ → ℝ → ℂ := fun q p => (1 / 2 : ℂ) *
    (fullPieceVelocity i p / fullPieceRoot i q p)
  have hV : Continuous (fun v : ℂ × ℝ => fullPieceVelocity i v.2) :=
    (fullPieceVelocity_continuous i).comp continuous_snd
  have hF : ContinuousOn (fun v : ℂ × ℝ => F v.1 v.2)
      (note9FullDomain ×ˢ Icc (0 : ℝ) 1) :=
    (fullPieceRoot_joint_continuous i).mul hV.continuousOn
  have hF' : ContinuousOn (fun v : ℂ × ℝ => F' v.1 v.2)
      (note9FullDomain ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (hV.continuousOn.div (fullPieceRoot_joint_continuous i)
      (fun v hv => fullPieceRoot_ne_zero i hv.1 hv.2))
  have hd (q : ℂ) (hq : q ∈ note9FullDomain) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun w => F w p) (F' q p) q := by
    have hh := (fullPieceRoot_parameter_hasDerivAt i hq hp).mul_const (fullPieceVelocity i p)
    convert hh using 1
    dsimp only [F']
    field_simp [fullPieceRoot_ne_zero i hq hp]
  have hi := hasDerivAt_unitInterval_integral_of_continuousOn note9FullDomain_open hF hF' hd hs
  convert hi using 1
  · rfl
  · simp only [F', intervalIntegral.integral_const_mul, fullPieceReciprocal]
    ring

lemma fullPieceReciprocal_hasDerivAt (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain) :
    HasDerivAt (fullPieceReciprocal i) (-fullPieceCubicMoment i s / 2) s := by
  let F : ℂ → ℝ → ℂ := fun q p => fullPieceVelocity i p / fullPieceRoot i q p
  let F' : ℂ → ℝ → ℂ := fun q p => (-1 / 2 : ℂ) *
    (fullPieceVelocity i p / fullPieceRoot i q p ^ 3)
  have hV : Continuous (fun v : ℂ × ℝ => fullPieceVelocity i v.2) :=
    (fullPieceVelocity_continuous i).comp continuous_snd
  have hF : ContinuousOn (fun v : ℂ × ℝ => F v.1 v.2)
      (note9FullDomain ×ˢ Icc (0 : ℝ) 1) :=
    hV.continuousOn.div (fullPieceRoot_joint_continuous i)
      (fun v hv => fullPieceRoot_ne_zero i hv.1 hv.2)
  have hF' : ContinuousOn (fun v : ℂ × ℝ => F' v.1 v.2)
      (note9FullDomain ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (hV.continuousOn.div ((fullPieceRoot_joint_continuous i).pow 3)
      (fun v hv => pow_ne_zero 3 (fullPieceRoot_ne_zero i hv.1 hv.2)))
  have hd (q : ℂ) (hq : q ∈ note9FullDomain) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun w => F w p) (F' q p) q := by
    have hh := (fullPieceRoot_parameter_hasDerivAt i hq hp).inv
      (fullPieceRoot_ne_zero i hq hp)
    have hh' := hh.const_mul (fullPieceVelocity i p)
    convert hh' using 1
    · funext w
      dsimp [F]
      ring
    · dsimp [F']
      field_simp [fullPieceRoot_ne_zero i hq hp]
  have hi := hasDerivAt_unitInterval_integral_of_continuousOn note9FullDomain_open hF hF' hd hs
  convert hi using 1
  · rfl
  · simp only [F', intervalIntegral.integral_const_mul, fullPieceCubicMoment]
    ring

def fullPiecePFPrimitive (i : Fin 7) (s : ℂ) (p : ℝ) : ℂ :=
  nativeRho s * nativePFPolynomial (fullPieceCoordinate i p) s / fullPieceRoot i s p

lemma fullDomain_bad_parameters {s : ℂ} (hs : s ∈ note9FullDomain) : s ≠ 0 ∧ s ≠ -4 / 3 := by
  constructor <;> intro he <;> have hi := hs.1
  · rw [he] at hi
    norm_num at hi
  · rw [he] at hi
    norm_num at hi

lemma fullPiecePFPrimitive_hasDerivAt (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fullPiecePFPrimitive i s)
      ((1 / fullPieceRoot i s p ^ 3 - nativeRho s * fullPieceRoot i s p) *
        fullPieceVelocity i p) p := by
  let u := fullPieceCoordinate i p
  let r := fullPieceRoot i s p
  let g := fullPieceVelocity i p
  let d := (u ^ 2 + 2 * u) / (2 * r)
  have hn : r ≠ 0 := fullPieceRoot_ne_zero i hs hp
  have ht : 2 * r * d = u ^ 2 + 2 * u := by dsimp [d]; field_simp [hn]
  have hb := fullDomain_bad_parameters hs
  have htan := nativePF_tangent_identity u s r d hb.1 hb.2 hn (fullPieceRoot_square i s p) ht
  have hP := (nativePFPolynomial_hasDerivAt u s).comp p (fullPieceCoordinate_hasDerivAt i p)
  have hR := fullPieceRoot_time_hasDerivAt i hs hp
  have hh := (hP.const_mul (nativeRho s)).div hR hn
  change HasDerivAt (fullPiecePFPrimitive i s)
    ((nativeRho s * (nativePFPolynomialU u s * g) * r -
      nativeRho s * nativePFPolynomial u s * ((u ^ 2 + 2 * u) * g / (2 * r))) / r ^ 2) p at hh
  convert hh using 1
  calc
    _ = (nativeRho s * (nativePFPolynomialU u s * r - nativePFPolynomial u s * d) /
        r ^ 2) * g := by rw [htan]
    _ = _ := by dsimp [d]; field_simp [hn]

lemma fullPiecePFPrimitive_integral (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain) :
    fullPieceCubicMoment i s - nativeRho s * fullPiecePeriod i s =
      fullPiecePFPrimitive i s 1 - fullPiecePFPrimitive i s 0 := by
  have hr := fullPieceRoot_continuousOn i hs
  have hV : ContinuousOn (fullPieceVelocity i) (Icc (0 : ℝ) 1) :=
    (fullPieceVelocity_continuous i).continuousOn
  have hc : ContinuousOn (fun p => (1 / fullPieceRoot i s p ^ 3 -
      nativeRho s * fullPieceRoot i s p) * fullPieceVelocity i p) (Icc (0 : ℝ) 1) :=
    ((continuousOn_const.div (hr.pow 3) (fun p hp => pow_ne_zero 3
      (fullPieceRoot_ne_zero i hs hp))).sub (continuousOn_const.mul hr)).mul hV
  have hP : Continuous (fun p => nativePFPolynomial (fullPieceCoordinate i p) s) := by
    unfold nativePFPolynomial
    have hu := fullPieceCoordinate_continuous i
    fun_prop
  have hB : ContinuousOn (fullPiecePFPrimitive i s) (Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul hP.continuousOn).div hr (fun p hp => fullPieceRoot_ne_zero i hs hp)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hB
    (fun p hp => fullPiecePFPrimitive_hasDerivAt i hs ⟨hp.1.le, hp.2.le⟩)
    (hc.intervalIntegrable_of_Icc (by norm_num))
  have he : (fun p : ℝ => (1 / fullPieceRoot i s p ^ 3 - nativeRho s * fullPieceRoot i s p) *
      fullPieceVelocity i p) = (fun p : ℝ => fullPieceVelocity i p / fullPieceRoot i s p ^ 3 -
        nativeRho s * (fullPieceRoot i s p * fullPieceVelocity i p)) := by funext p; ring
  rw [he, intervalIntegral.integral_sub (fullPieceMoment_integrable 3 i hs)
    ((fullPiecePeriod_integrable i hs).const_mul (nativeRho s)),
    intervalIntegral.integral_const_mul] at hFTC
  exact hFTC

lemma fullLiteralCubicMoment_eq {s : ℂ} (hs : s ∈ note9FullDomain) :
    fullLiteralCubicMoment s = nativeRho s * fullLiteralPeriod s := by
  have he := fullPiece_endpoint_sum_zero hs (fun u r => nativeRho s * nativePFPolynomial u s / r)
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 7))) rfl
    (fun i _ => fullPiecePFPrimitive_integral i hs)
  change (∑ i : Fin 7, (fullPieceCubicMoment i s - nativeRho s * fullPiecePeriod i s)) =
    ∑ i : Fin 7, (fullPiecePFPrimitive i s 1 - fullPiecePFPrimitive i s 0) at hsum
  rw [show (∑ i : Fin 7, (fullPiecePFPrimitive i s 1 - fullPiecePFPrimitive i s 0)) = 0
    from he, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  exact sub_eq_zero.mp hsum

lemma fullLiteralPeriod_hasDerivAt {s : ℂ} (hs : s ∈ note9FullDomain) :
    HasDerivAt fullLiteralPeriod (fullLiteralReciprocal s / 2) s := by
  have hh := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 7)))
    (fun i _ => fullPiecePeriod_hasDerivAt i hs)
  convert hh using 1
  · funext q
    simp only [fullLiteralPeriod, Finset.sum_apply]
  · simp only [fullLiteralReciprocal, Finset.sum_div]

lemma fullLiteralReciprocal_hasDerivAt {s : ℂ} (hs : s ∈ note9FullDomain) :
    HasDerivAt fullLiteralReciprocal (-fullLiteralCubicMoment s / 2) s := by
  have hh := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 7)))
    (fun i _ => fullPieceReciprocal_hasDerivAt i hs)
  convert hh using 1
  · funext q
    simp only [fullLiteralReciprocal, Finset.sum_apply]
  · change -(∑ i : Fin 7, fullPieceCubicMoment i s) / 2 =
      ∑ i : Fin 7, -fullPieceCubicMoment i s / 2
    rw [← Finset.sum_div, Finset.sum_neg_distrib]

lemma nativeNote9CWPeriod_hasDerivAt_full {s : ℂ} (hs : s ∈ note9FullDomain) :
    HasDerivAt nativeNote9CWPeriod (nativeNote9CWReciprocalPeriod s / 2) s := by
  have he : fullLiteralPeriod = nativeNote9CWPeriod := funext fullLiteralPeriod_eq
  simpa only [he, fullLiteralReciprocal_eq] using fullLiteralPeriod_hasDerivAt hs

lemma nativeNote9CWReciprocal_hasDerivAt_full {s : ℂ} (hs : s ∈ note9FullDomain) :
    HasDerivAt nativeNote9CWReciprocalPeriod (-(nativeRho s * nativeNote9CWPeriod s) / 2) s := by
  have he : fullLiteralReciprocal = nativeNote9CWReciprocalPeriod := funext fullLiteralReciprocal_eq
  simpa only [he, fullLiteralCubicMoment_eq hs, fullLiteralPeriod_eq] using
    fullLiteralReciprocal_hasDerivAt hs

/-- The unchanged total literal period is analytic on the original full D+21/4. -/
theorem nativeNote9CWPeriod_analytic_full : AnalyticOnNhd ℂ nativeNote9CWPeriod note9FullDomain :=
  DifferentiableOn.analyticOnNhd (fun _ hs =>
    (nativeNote9CWPeriod_hasDerivAt_full hs).differentiableAt.differentiableWithinAt)
      note9FullDomain_open

theorem nativeNote9CWReciprocal_analytic_full :
    AnalyticOnNhd ℂ nativeNote9CWReciprocalPeriod note9FullDomain :=
  DifferentiableOn.analyticOnNhd (fun _ hs =>
    (nativeNote9CWReciprocal_hasDerivAt_full hs).differentiableAt.differentiableWithinAt)
      note9FullDomain_open

theorem nativeNote9CWPeriod_picard_fuchs_full {s : ℂ} (hs : s ∈ note9FullDomain) :
    deriv (deriv nativeNote9CWPeriod) s +
      (5 / (12 * s * (3 * s + 4))) * nativeNote9CWPeriod s = 0 := by
  have hL := (nativeNote9CWReciprocal_hasDerivAt_full hs).div_const 2
  have he : deriv nativeNote9CWPeriod =ᶠ[𝓝 s]
      fun q => nativeNote9CWReciprocalPeriod q / 2 := by
    filter_upwards [note9FullDomain_open.mem_nhds hs] with q hq
    exact (nativeNote9CWPeriod_hasDerivAt_full hq).deriv
  rw [(hL.congr_of_eventuallyEq he).deriv]
  unfold nativeRho
  field_simp
  ring

end WP.Analysis.PainleveNote9FullDomain
