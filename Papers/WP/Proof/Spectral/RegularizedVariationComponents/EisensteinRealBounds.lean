import Papers.WP.Proof.External.ActualResidualScattering
import Papers.WP.Proof.Spectral.V5FiniteAreaSpectralStatements

/-! Bounds at the actual width-one Eisenstein endpoint from its positive
real series and its already registered residue on the physical quotient. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
open scoped MatrixGroups UpperHalfPlane Topology ENNReal

namespace WP.V5.Stage1.RegularizedHeat.ResidualEndpoint

open Set Filter MeasureTheory WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)

def eisensteinCosetHeight (a : Fin C.count) (z : ℍ) (q : CuspCosets Γ C a) : ℝ :=
  ((C.scaling a)⁻¹ • ((q.out : Γ) : SL(2, ℝ)) • z).im

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem eisensteinCosetHeight_pos (a : Fin C.count) (z : ℍ) (q : CuspCosets Γ C a) :
    0 < eisensteinCosetHeight Γ C a z q :=
  ((C.scaling a)⁻¹ • ((q.out : Γ) : SL(2, ℝ)) • z).im_pos

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem eisensteinCosetHeight_le (a : Fin C.count) (z w : ℍ) (q : CuspCosets Γ C a) :
    eisensteinCosetHeight Γ C a z q ≤ eisensteinCosetHeight Γ C a w q * Real.exp (dist z w) := by
  unfold eisensteinCosetHeight
  simpa only [dist_smul] using UpperHalfPlane.im_le_im_mul_exp_dist
    ((C.scaling a)⁻¹ • ((q.out : Γ) : SL(2, ℝ)) • z)
    ((C.scaling a)⁻¹ • ((q.out : Γ) : SL(2, ℝ)) • w)

set_option maxHeartbeats 500000 in
-- The positive real expansion compares complex and real convergent series.
omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem realEisenstein_expansion (hE : EisensteinIdentification Γ C E)
    (a : Fin C.count) (t : ℝ) (ht : 1 < t) (z : ℍ) :
    Summable (fun q => eisensteinCosetHeight Γ C a z q ^ t) ∧
      E a (t : ℂ) (OrbitSurface.projection Γ z) =
        Complex.ofReal (∑' q, eisensteinCosetHeight Γ C a z q ^ t) := by
  obtain ⟨hSum,hValue⟩ := hE.1 a (t : ℂ) (by simpa only [Complex.ofReal_re] using ht) z
  have hTerm : initialEisensteinTerm Γ C a (t : ℂ) z =
      fun q => Complex.ofReal (eisensteinCosetHeight Γ C a z q ^ t) :=
    funext (fun q => (Complex.ofReal_cpow (eisensteinCosetHeight_pos Γ C a z q).le t).symm)
  rw [hTerm] at hSum hValue
  exact ⟨Complex.summable_ofReal.mp hSum,hValue.trans (Complex.ofReal_tsum _).symm⟩

set_option maxHeartbeats 500000 in
-- The comparison takes pointwise hyperbolic distortion through the convergent sums.
omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The literal positive series compares two points by the exact
hyperbolic height distortion, uniformly over every peripheral coset. -/
theorem real_eisenstein_height_distortion (hE : EisensteinIdentification Γ C E)
    (a : Fin C.count) (t : ℝ) (ht : 1 < t) (z w : ℍ) :
    ‖E a (t : ℂ) (OrbitSurface.projection Γ z)‖ ≤
      Real.exp (t * dist z w) * ‖E a (t : ℂ) (OrbitSurface.projection Γ w)‖ := by
  obtain ⟨hz,hzE⟩ := realEisenstein_expansion Γ C E hE a t ht z
  obtain ⟨hw,hwE⟩ := realEisenstein_expansion Γ C E hE a t ht w
  have hs (x : ℍ) : 0 ≤ ∑' q, eisensteinCosetHeight Γ C a x q ^ t :=
    tsum_nonneg (fun q => Real.rpow_nonneg (eisensteinCosetHeight_pos Γ C a x q).le _)
  rw [hzE,hwE,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (hs z),abs_of_nonneg (hs w), ← tsum_mul_left]
  refine hz.tsum_le_tsum (fun q => ?_) (hw.mul_left _)
  calc
    _ ≤ (eisensteinCosetHeight Γ C a w q * Real.exp (dist z w)) ^ t :=
      Real.rpow_le_rpow (eisensteinCosetHeight_pos Γ C a z q).le
        (eisensteinCosetHeight_le Γ C a z w q) (by linarith)
    _ = _ := by
      rw [Real.mul_rpow (eisensteinCosetHeight_pos Γ C a w q).le (Real.exp_nonneg _),
        ← Real.exp_mul, mul_comm (dist z w), mul_comm (eisensteinCosetHeight Γ C a w q ^ t)]

theorem ofReal_tendsto_right_one :
    Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [Complex.ofReal_one] using
      (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change (t : ℂ) ≠ 1
    exact fun h => (ne_of_gt (show (1 : ℝ) < t from ht)) (by exact_mod_cast h)

set_option maxHeartbeats 500000 in
-- The ball bound combines the real expansion with the lifted metric distortion.
/-- Right-hand local boundedness of the rescaled actual Eisenstein series
on each finite-radius lift ball. The anchor is a genuine point with its
actual residue, supplied by the same surface area measure. -/
theorem actual_eisenstein_rescaled_bounded_on_lift_balls
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (a : Fin C.count) :
    ∃ w : ℍ, ∀ R : ℝ, ∃ K : ℝ, 0 < K ∧
      ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ), ∀ z : ℍ, dist z w ≤ R →
        ‖((t : ℂ) - 1) * E a (t : ℂ) (OrbitSurface.projection Γ z)‖ ≤ K := by
  obtain ⟨r,_,_,_,hRes,_,_,_⟩ :=
    Classical.actual_eisenstein_residue_gram Γ C E hG hE hf 1 (by norm_num) le_rfl
  have hμ : ActualPDE.surfaceArea Γ ≠ 0 := by
    intro h
    exact (CompleteFiniteType.actual_area_positive Γ).ne'
      (show ActualPDE.surfaceArea Γ univ = 0 by simp [h])
  let : NeBot (ae (ActualPDE.surfaceArea Γ)) := ae_neBot.2 hμ
  obtain ⟨x,hx⟩ := (hRes a).exists
  obtain ⟨w,rfl⟩ := OrbitSurface.projection_surjective Γ x
  refine ⟨w,fun R => ?_⟩
  let U := ‖r a (OrbitSurface.projection Γ w)‖ + 1
  have hU : 0 < U := by dsimp [U]; positivity
  refine ⟨Real.exp (2*R) * U, mul_pos (Real.exp_pos _) hU,?_⟩
  have hLim : Tendsto (fun t : ℝ =>
      ‖((t : ℂ) - 1) * E a (t : ℂ) (OrbitSurface.projection Γ w)‖)
      (𝓝[>] (1 : ℝ)) (𝓝 ‖r a (OrbitSurface.projection Γ w)‖) := by
    simpa only [Complex.ofReal_one,Function.comp_def] using (hx.comp ofReal_tendsto_right_one).norm
  have hSmall : ∀ᶠ t : ℝ in 𝓝[>] 1, t < 2 :=
    mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds (show (1 : ℝ) < 2 by norm_num))
  have hNorm : ∀ᶠ t : ℝ in 𝓝[>] 1,
      ‖((t : ℂ) - 1) * E a (t : ℂ) (OrbitSurface.projection Γ w)‖ < U :=
    hLim.eventually (eventually_lt_nhds (by dsimp [U]; linarith))
  filter_upwards [self_mem_nhdsWithin,hSmall,hNorm] with t ht ht₂ hN z hz
  rw [norm_mul]
  calc
    _ ≤ ‖(t : ℂ) - 1‖ * (Real.exp (t*dist z w) * ‖E a (t : ℂ) (OrbitSurface.projection Γ w)‖) :=
      mul_le_mul_of_nonneg_left (real_eisenstein_height_distortion Γ C E hE a t ht z w)
        (norm_nonneg _)
    _ = Real.exp (t*dist z w) * ‖((t : ℂ) - 1) * E a (t : ℂ) (OrbitSurface.projection Γ w)‖ := by
      rw [norm_mul,mul_left_comm]
    _ ≤ Real.exp (2*R) * U := by
      have hExp : t*dist z w ≤ 2*R :=
        (mul_le_mul_of_nonneg_right ht₂.le dist_nonneg).trans
          (mul_le_mul_of_nonneg_left hz (by norm_num))
      exact mul_le_mul (Real.exp_le_exp.mpr hExp) hN.le (norm_nonneg _) (Real.exp_nonneg _)

set_option maxHeartbeats 500000 in
-- The difference estimate compares the same cusp terms on both lifted points.
omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem eisenstein_rescaled_difference (hE : EisensteinIdentification Γ C E)
    (a : Fin C.count) (t : ℝ) (ht : 1 < t) (z w : ℍ) :
    let F := fun x => ((t : ℂ)-1)*E a (t : ℂ) (OrbitSurface.projection Γ x)
    ‖F z-F w‖ ≤ (Real.exp (t*dist z w)-1)*max ‖F z‖ ‖F w‖ := by
  intro F
  let b := Real.exp (t*dist z w)
  have hb : 1 ≤ b := Real.one_le_exp_iff.mpr (mul_nonneg (by linarith) dist_nonneg)
  have hD (x y : ℍ) : ‖F x‖ ≤ Real.exp (t*dist x y)*‖F y‖ := by
    dsimp only [F]
    rw [norm_mul,norm_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (real_eisenstein_height_distortion Γ C E hE a t ht x y) (norm_nonneg _)
  have hReal (x : ℍ) : F x = (‖F x‖ : ℂ) := by
    obtain ⟨_,hE'⟩ := realEisenstein_expansion Γ C E hE a t ht x
    let S := ∑' q, eisensteinCosetHeight Γ C a x q ^ t
    have hS : 0 ≤ S :=
      tsum_nonneg (fun q => Real.rpow_nonneg (eisensteinCosetHeight_pos Γ C a x q).le _)
    have hF : F x = Complex.ofReal ((t-1)*S) := by
      change ((t : ℂ)-1)*E a (t : ℂ) (OrbitSurface.projection Γ x) = _
      rw [hE',Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
    rw [hF,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.le) hS)]
  have hz : ‖F z‖-‖F w‖ ≤ (b-1)*max ‖F z‖ ‖F w‖ := by
    have hw : ‖F z‖-‖F w‖ ≤ (b-1)*‖F w‖ := by
      rw [sub_mul,one_mul]
      exact sub_le_sub_right (hD z w) _
    exact hw.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hb))
  have hw : ‖F w‖-‖F z‖ ≤ (b-1)*max ‖F z‖ ‖F w‖ := by
    have hz : ‖F w‖-‖F z‖ ≤ (b-1)*‖F z‖ := by
      rw [sub_mul,one_mul]
      exact sub_le_sub_right (by simpa only [dist_comm w z] using hD w z) _
    exact hz.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hb))
  nth_rw 1 [hReal z,hReal w]
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [hw],hz⟩

set_option maxHeartbeats 500000 in
-- The global right residue follows from the local bounds and almost-everywhere residue.
/-- The actual constant surface residue is read on every point of the
lift, including points on the physical width-one horocycles. -/
theorem actual_eisenstein_everywhere_right_residue
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (a : Fin C.count) (c : ℂ)
    (hRes : ∀ᵐ x ∂ActualPDE.surfaceArea Γ,
      Tendsto (fun s : ℂ => (s-1)*E a s x) (𝓝[≠] (1 : ℂ)) (𝓝 c))
    (z : ℍ) :
    Tendsto (fun t : ℝ => ((t : ℂ)-1)*E a (t : ℂ) (OrbitSurface.projection Γ z))
      (𝓝[>] (1 : ℝ)) (𝓝 c) := by
  let F := fun (t : ℝ) (w : ℍ) => ((t : ℂ)-1)*E a (t : ℂ) (OrbitSurface.projection Γ w)
  obtain ⟨w₀,hB⟩ := actual_eisenstein_rescaled_bounded_on_lift_balls Γ C E hE hf hG a
  let R := dist z w₀+1
  obtain ⟨K,hK,hKbound⟩ := hB R
  apply Metric.tendsto_nhds.mpr
  intro e he
  let Q := 1 + e/(4*K)
  have hQ : 1 < Q := lt_add_of_pos_right _ (div_pos he (by positivity))
  let d := min 1 (Real.log Q/2)
  have hd : 0 < d := lt_min zero_lt_one (div_pos (Real.log_pos hQ) (by norm_num))
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hdQ : 2*d ≤ Real.log Q := by
    have h := min_le_right (1 : ℝ) (Real.log Q/2)
    linarith
  have hOpen : IsOpen (OrbitSurface.projection Γ '' Metric.ball z d) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ Metric.isOpen_ball
  have hPos : 0 < ActualPDE.surfaceArea Γ (OrbitSurface.projection Γ '' Metric.ball z d) :=
    hOpen.measure_pos _ ⟨_,z,Metric.mem_ball_self hd,rfl⟩
  have hWitness : ∃ w ∈ Metric.ball z d,
       Tendsto (fun s : ℂ => (s-1)*E a s (OrbitSurface.projection Γ w)) (𝓝[≠] (1 : ℂ)) (𝓝 c) := by
    by_contra h
    have hAvoid : ∀ᵐ x ∂ActualPDE.surfaceArea Γ,
      x ∉ OrbitSurface.projection Γ '' Metric.ball z d := by
      filter_upwards [hRes] with x hx
      rintro ⟨y,hy,rfl⟩
      exact h ⟨y,hy,hx⟩
    rw [ae_iff] at hAvoid
    exact hPos.ne' (by simpa only [not_not,Set.ofPred_mem_eq] using hAvoid)
  obtain ⟨w,hw,hW⟩ := hWitness
  have hDist : dist z w < d := by simpa only [Metric.mem_ball,dist_comm w z] using hw
  have hW' : Tendsto (fun t : ℝ => F t w) (𝓝[>] (1 : ℝ)) (𝓝 c) :=
    by simpa only [F,Function.comp_def] using hW.comp ofReal_tendsto_right_one
  have hSmall : ∀ᶠ t : ℝ in 𝓝[>] 1, t < 2 :=
    mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds (show (1 : ℝ) < 2 by norm_num))
  filter_upwards [self_mem_nhdsWithin,hSmall,hKbound,
    Metric.tendsto_nhds.mp hW' (e/2) (by positivity)]
    with t ht ht₂ hBound hNear
  have hzR : dist z w₀ ≤ R := by dsimp [R]; linarith
  have hwR : dist w w₀ ≤ R := by
    apply (dist_triangle w z w₀).trans
    change dist w z + dist z w₀ ≤ dist z w₀+1
    have hwz : dist w z < d := hw
    linarith
  have hM : max ‖F t z‖ ‖F t w‖ ≤ K := max_le (hBound z hzR) (hBound w hwR)
  have hExp : Real.exp (t*dist z w) ≤ Q := by
    rw [← Real.exp_log (by linarith : 0 < Q)]
    exact Real.exp_le_exp.mpr
      (((mul_le_mul_of_nonneg_right ht₂.le dist_nonneg).trans
        (mul_le_mul_of_nonneg_left hDist.le (by norm_num))).trans hdQ)
  have hDiff : dist (F t z) (F t w) ≤ e/4 := by
    rw [dist_eq_norm]
    calc
      _ ≤ (Real.exp (t*dist z w)-1)*max ‖F t z‖ ‖F t w‖ :=
        eisenstein_rescaled_difference Γ C E hE a t ht z w
      _ ≤ (Q-1)*K :=
        mul_le_mul (sub_le_sub_right hExp _) hM (le_trans (norm_nonneg _) (le_max_left _ _))
          (sub_nonneg.mpr hQ.le)
      _ = _ := by dsimp [Q]; field_simp [hK.ne']; ring
  change dist (F t z) c < e
  exact (dist_triangle (F t z) (F t w) c).trans_lt (by linarith)

omit [IsCancelSMul Γ ℍ] in
private theorem real_eisenstein_lift_measurable (hE : EisensteinIdentification Γ C E)
    (a : Fin C.count) (t : ℝ) (ht : 1 < t) :
    Measurable (fun z : ℍ => E a (t : ℂ) (OrbitSurface.projection Γ z)) := by
  have hF : (fun z : ℍ => E a (t : ℂ) (OrbitSurface.projection Γ z)) =
      fun z => Complex.ofReal (∑' q, eisensteinCosetHeight Γ C a z q ^ t) :=
    funext (fun z => (realEisenstein_expansion Γ C E hE a t ht z).2)
  rw [hF]
  apply Complex.continuous_ofReal.measurable.comp
  apply Measurable.tsum
  intro q
  apply (Real.continuous_rpow_const (by linarith : 0 ≤ t)).measurable.comp
  exact (UpperHalfPlane.continuous_im.comp ((isometry_smul ℍ (C.scaling a)⁻¹).continuous.comp
    (isometry_smul ℍ ((q.out : Γ) : SL(2, ℝ))).continuous)).measurable

set_option maxHeartbeats 500000 in
-- The scalar endpoint residue is obtained by integrating the original rescaled series.
/-- The width-one trace of the actual endpoint residue equals the same
constant coefficient, with no almost-everywhere inference on a measure-zero
horocycle. -/
theorem actual_scattering_endpoint_right_residue
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (i a : Fin C.count) (c : ℂ)
    (hRes : ∀ᵐ x ∂ActualPDE.surfaceArea Γ,
      Tendsto (fun s : ℂ => (s-1)*E a s x) (𝓝[≠] (1 : ℂ)) (𝓝 c)) :
    Tendsto (fun t : ℝ => ((t : ℂ)-1)*scatteringMatrix Γ C E (t : ℂ) i a)
      (𝓝[>] (1 : ℝ)) (𝓝 c) := by
  let p (x : ℝ) : ℍ := C.scaling i • Cusps.upperPoint x ⟨1,by norm_num⟩
  let μ := (volume : Measure ℝ).restrict (Icc 0 1)
  have hμ : μ univ = 1 := by simp [μ,Real.volume_Icc]
  let : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  have hp : Continuous p := by
    apply (isometry_smul ℍ (C.scaling i)).continuous.comp
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : ℝ => (x : ℂ)+(1 : ℂ)*Complex.I)
    fun_prop
  have hBdd : Bornology.IsBounded (p '' Icc 0 1) := (isCompact_Icc.image hp).isBounded
  obtain ⟨w,hW⟩ := actual_eisenstein_rescaled_bounded_on_lift_balls Γ C E hE hf hG a
  obtain ⟨R,hR⟩ := hBdd.subset_closedBall w
  obtain ⟨K,_,hK⟩ := hW R
  let F (t x : ℝ) := ((t : ℂ)-1)*E a (t : ℂ) (OrbitSurface.projection Γ (p x))
  have hF : ∀ᶠ t : ℝ in 𝓝[>] 1, AEStronglyMeasurable (F t) μ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (measurable_const.mul
      ((real_eisenstein_lift_measurable Γ C E hE a t ht).comp hp.measurable)).aestronglyMeasurable
  have hBound : ∀ᶠ t : ℝ in 𝓝[>] 1, ∀ᵐ x ∂μ, ‖F t x‖ ≤ K := by
    filter_upwards [hK] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Icc (μ := (volume : Measure ℝ))] with x hx
    exact ht (p x) (hR ⟨x,hx,rfl⟩)
  have hInt := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => K) hF hBound
    (integrable_const K) (Filter.Eventually.of_forall (fun x =>
      actual_eisenstein_everywhere_right_residue Γ C E hE hf hG a c hRes (p x)) :
        ∀ᵐ x ∂μ, Tendsto (fun t => F t x) (𝓝[>] (1 : ℝ)) (𝓝 c))
  have hIntc : Tendsto (fun t : ℝ => ∫ x, F t x ∂μ) (𝓝[>] (1 : ℝ)) (𝓝 c) := by
    simpa only [integral_const,Measure.real,hμ,ENNReal.toReal_one,one_smul] using hInt
  let δ : ℂ := if i=a then 1 else 0
  have hLim : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    ofReal_tendsto_right_one.mono_right nhdsWithin_le_nhds
  have hδ : Tendsto (fun t : ℝ => ((t : ℂ)-1)*δ) (𝓝[>] (1 : ℝ)) (𝓝 0) :=
    by simpa only [sub_self,zero_mul] using
      (hLim.sub (tendsto_const_nhds (x := (1 : ℂ)))).mul_const δ
  have hI : Tendsto (fun t : ℝ => (∫ x, F t x ∂μ)-((t : ℂ)-1)*δ)
      (𝓝[>] (1 : ℝ)) (𝓝 c) := by
    simpa only [sub_zero] using hIntc.sub hδ
  apply hI.congr'
  refine Filter.Eventually.of_forall (fun t => ?_)
  change (∫ x, F t x ∂μ)-((t : ℂ)-1)*δ = _
  rw [show (∫ x, F t x ∂μ) =
      ((t : ℂ)-1) * ∫ x, E a (t : ℂ) (OrbitSurface.projection Γ (p x)) ∂μ
        from integral_const_mul _ _]
  change _ = ((t : ℂ)-1)*((∫ x, E a (t : ℂ) (OrbitSurface.projection Γ (p x)) ∂μ)-δ)
  rw [mul_sub]

end WP.V5.Stage1.RegularizedHeat.ResidualEndpoint
