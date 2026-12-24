import Papers.WP.Proof.Spectral.EisensteinConstantTerm.InitialConstantTerm

/-! The actual outgoing remainder has the predicted uniform decay on an
original width-one cusp in the initial half-plane. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (i j : Fin C.count)
  (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)

/-- The value on the actual cusp after subtracting the incoming diagonal height wave. -/
def initialOutgoingCuspValue (s : ℂ) (x : ℝ) (y : {y : ℝ // 0 < y}) : ℂ :=
  E j s (Cusps.horocyclePoint Γ (C.scaling i) x y) -
    (if i = j then (y.val : ℂ)^s else 0)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem diagonal_summand_sum (s : ℂ) (x : ℝ) (y : {y : ℝ // 0 < y}) :
    (∑' q : {q : CuspCosets Γ C j // IsDiagonalCuspCoset Γ C i j q},
      initialEisensteinTerm Γ C j s (C.scaling i • Cusps.upperPoint x y) q.val) =
      if i = j then (y.val : ℂ)^s else 0 := by
  classical
  by_cases h : i = j
  · subst i
    let q₀ : {q : CuspCosets Γ C j // IsDiagonalCuspCoset Γ C j j q} :=
      ⟨leftPeripheralCoset Γ C j 1,rfl,rfl⟩
    rw [tsum_eq_single q₀ (fun q hq => (hq (Subtype.ext q.property.2)).elim),ite_eq_left rfl]
    change initialEisensteinTerm Γ C j s (C.scaling j • Cusps.upperPoint x y)
      (leftPeripheralCoset Γ C j 1) = _
    rw [initial_eisenstein_term_of_left_peripheral_representative Γ C j]
    simp [Cusps.upperPoint]
  · let : IsEmpty {q : CuspCosets Γ C j // IsDiagonalCuspCoset Γ C i j q} := ⟨fun q => h q.property.1⟩
    simp [h]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The outgoing pointwise remainder is exactly the ordinary part of the original sum. -/
theorem initial_outgoing_cusp_value_eq_tsum_of_initial (hE : InitialEisensteinIdentification Γ C E)
    (s : ℂ) (hs : 1 < s.re) (x : ℝ) (y : {y : ℝ // 0 < y}) :
    initialOutgoingCuspValue Γ C i j E s x y =
      ∑' q : OrdinaryCuspCoset Γ C i j,
        initialEisensteinTerm Γ C j s (C.scaling i • Cusps.upperPoint x y) q.val := by
  have h := hE j s hs (C.scaling i • Cusps.upperPoint x y)
  rw [initialOutgoingCuspValue,Cusps.horocyclePoint,h.2,
    ← h.1.tsum_subtype_add_tsum_subtype_compl {q | IsDiagonalCuspCoset Γ C i j q}]
  change ((∑' q : {q : CuspCosets Γ C j // IsDiagonalCuspCoset Γ C i j q},
      initialEisensteinTerm Γ C j s (C.scaling i • Cusps.upperPoint x y) q.val) +
    (∑' q : OrdinaryCuspCoset Γ C i j,
      initialEisensteinTerm Γ C j s (C.scaling i • Cusps.upperPoint x y) q.val)) - _ = _
  rw [diagonal_summand_sum Γ C i j s x y]
  abel

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem initial_outgoing_cusp_value_eq_tsum (hE : EisensteinIdentification Γ C E)
    (s : ℂ) (hs : 1 < s.re) (x : ℝ) (y : {y : ℝ // 0 < y}) :
    initialOutgoingCuspValue Γ C i j E s x y =
      ∑' q : OrdinaryCuspCoset Γ C i j,
        initialEisensteinTerm Γ C j s (C.scaling i • Cusps.upperPoint x y) q.val :=
  initial_outgoing_cusp_value_eq_tsum_of_initial Γ C i j E hE.1 s hs x y

private theorem period_dist_le (x t : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (y : {y : ℝ // 0 < y}) (hy : 1 ≤ y.val) : dist (Cusps.upperPoint x y) (Cusps.upperPoint t y) ≤ 1 := by
  refine (UpperHalfPlane.dist_le_dist_coe_div_sqrt _ _).trans ?_
  have hY (r : ℝ) : (Cusps.upperPoint r y).im = y.val := by simp [Cusps.upperPoint]
  rw [hY,hY]
  change dist ((x : ℂ) + (y.val : ℂ)*Complex.I) ((t : ℂ) + (y.val : ℂ)*Complex.I) /
    Real.sqrt (y.val*y.val) ≤ 1
  rw [dist_add_right,Complex.dist_eq,← Complex.ofReal_sub,Complex.norm_real,← sq,Real.sqrt_sq y.property.le]
  exact (div_le_iff₀ y.property).mpr (by rw [one_mul]; exact (abs_le.mpr ⟨by linarith [hx.1,ht.2],by linarith [hx.2,ht.1]⟩).trans hy)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem initial_term_norm_eq_real_part (s : ℂ) (z : ℍ) (q : CuspCosets Γ C j) :
    ‖initialEisensteinTerm Γ C j s z q‖ = (initialEisensteinTerm Γ C j (s.re : ℂ) z q).re := by
  let b := ((C.scaling j)⁻¹ • ((q.out : Γ) : SL(2,ℝ)) • z).im
  have hb : 0 < b := UpperHalfPlane.im_pos _
  change ‖(b : ℂ)^s‖ = ((b : ℂ)^((s.re : ℝ) : ℂ)).re
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hb,← Complex.ofReal_cpow hb.le,Complex.ofReal_re]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem initial_outgoing_value_interval_integrable (hE : InitialEisensteinIdentification Γ C E)
    (s : ℂ) (hs : 1 < s.re) (y : {y : ℝ // 0 < y}) :
    IntegrableOn (fun x => initialOutgoingCuspValue Γ C i j E s x y) (Icc (0:ℝ) 1) := by
  have hP : Continuous (fun x => Cusps.upperPoint x y) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : ℝ => (x : ℂ) + (y.val : ℂ)*Complex.I)
    exact Complex.continuous_ofReal.add continuous_const
  have h := (initial_eisenstein_lift_continuous_of_initial Γ C E hE j s hs).comp
    ((isometry_smul ℍ (C.scaling i)).continuous.comp hP)
  exact (h.sub continuous_const).continuousOn.integrableOn_compact isCompact_Icc

/-- In the original cusp frame, subtracting the incoming wave leaves a
uniform bound by the actual real-parameter scattering coefficient times
`y ^ (1 - s.re)`. In particular the original remainder is square-integrable
against the cusp density above a positive cutoff. -/
theorem initial_outgoing_cusp_value_bound_of_initial (hE : InitialEisensteinIdentification Γ C E)
    (s : ℂ) (hs : 1 < s.re) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1)
    (y : {y : ℝ // 0 < y}) (hy : 1 ≤ y.val) :
    ‖initialOutgoingCuspValue Γ C i j E s x y‖ ≤
      Real.exp s.re * (scatteringMatrix Γ C E (s.re : ℂ) i j).re * y.val^(1-s.re) := by
  let T (r : ℂ) (t : ℝ) (q : OrdinaryCuspCoset Γ C i j) :=
    initialEisensteinTerm Γ C j r (C.scaling i • Cusps.upperPoint t y) q.val
  let σ : ℂ := (s.re : ℂ)
  have hs' : 1 < σ.re := by simpa [σ] using hs
  have hS (r : ℂ) (hr : 1 < r.re) (t : ℝ) : Summable (T r t) :=
    (hE j r hr (C.scaling i • Cusps.upperPoint t y)).1.subtype _
  have hPoint (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖initialOutgoingCuspValue Γ C i j E s x y‖ ≤
        Real.exp s.re * (initialOutgoingCuspValue Γ C i j E σ t y).re := by
    rw [initial_outgoing_cusp_value_eq_tsum_of_initial Γ C i j E hE s hs x y,
      initial_outgoing_cusp_value_eq_tsum_of_initial Γ C i j E hE σ hs' t y]
    change ‖∑' q, T s x q‖ ≤ Real.exp s.re * (∑' q, T σ t q).re
    refine (norm_tsum_le_tsum_norm (hS s hs x).norm).trans ?_
    rw [Complex.re_tsum (hS σ hs' t),← tsum_mul_left]
    refine (hS s hs x).norm.tsum_le_tsum (fun q => ?_) ((Complex.hasSum_re (hS σ hs' t).hasSum).summable.mul_left _)
    rw [← initial_term_norm_eq_real_part Γ C j s (C.scaling i • Cusps.upperPoint t y) q.val]
    have hD : dist (C.scaling i • Cusps.upperPoint x y) (C.scaling i • Cusps.upperPoint t y) ≤ 1 := by
      rw [(isometry_smul ℍ (C.scaling i)).dist_eq]
      exact period_dist_le x t hx ht y hy
    simpa only [T,one_mul] using initialEisensteinTerm_dist_le Γ C j s (by linarith) q.val _ _ 1 hD
  let μ := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
  have hμ : μ Set.univ = 1 := by simp [μ,Real.volume_Icc]
  have : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  have hI : Integrable (fun t => initialOutgoingCuspValue Γ C i j E σ t y) μ :=
    initial_outgoing_value_interval_integrable Γ C i j E hE σ hs' y
  have hIR : Integrable (fun t => (initialOutgoingCuspValue Γ C i j E σ t y).re) μ :=
    Complex.reCLM.integrable_comp hI
  have hM := integral_mono_ae (μ := μ) (integrable_const ‖initialOutgoingCuspValue Γ C i j E s x y‖)
    (hIR.const_mul (Real.exp s.re)) ((ae_restrict_mem measurableSet_Icc).mono hPoint)
  rw [integral_const,measureReal_def,hμ,ENNReal.toReal_one,one_smul,integral_const_mul] at hM
  have hRange := Complex.reCLM.integral_comp_comm hI
  change (∫ t, (initialOutgoingCuspValue Γ C i j E σ t y).re ∂μ) =
    (∫ t, initialOutgoingCuspValue Γ C i j E σ t y ∂μ).re at hRange
  rw [hRange] at hM
  have hDef : (∫ t, initialOutgoingCuspValue Γ C i j E σ t y ∂μ) =
      (y.val : ℂ)^(1-σ) * scatteringMatrix Γ C E σ i j := by
    have hEInt : Integrable (fun t => E j σ (Cusps.horocyclePoint Γ (C.scaling i) t y)) μ := by
      convert hI.add (integrable_const (if i = j then (y.val : ℂ)^σ else 0)) using 1
      funext t
      change _ = initialOutgoingCuspValue Γ C i j E σ t y +
        (if i = j then (y.val : ℂ)^σ else 0)
      exact (sub_add_cancel _ _).symm
    rw [show (fun t => initialOutgoingCuspValue Γ C i j E σ t y) =
      (fun t => E j σ (Cusps.horocyclePoint Γ (C.scaling i) t y) -
        (if i = j then (y.val : ℂ)^σ else 0)) from rfl,
      integral_sub hEInt (integrable_const _),integral_const,measureReal_def,hμ,ENNReal.toReal_one,one_smul]
    rw [show (∫ t, E j σ (Cusps.horocyclePoint Γ (C.scaling i) t y) ∂μ) =
      ∫ t : ℝ in Icc (0:ℝ) 1, E j σ (Cusps.horocyclePoint Γ (C.scaling i) t y) from rfl,
      initial_eisenstein_constant_term_of_initial Γ C i j E hE σ hs' y,add_sub_cancel_left]
  rw [hDef] at hM
  rw [show 1-σ = ((1-s.re : ℝ) : ℂ) by simp [σ],
    ← Complex.ofReal_cpow y.property.le,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hM
  simpa only [σ,mul_left_comm,mul_assoc,mul_comm] using hM

theorem initial_outgoing_cusp_value_bound (hE : EisensteinIdentification Γ C E)
    (s : ℂ) (hs : 1 < s.re) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1)
    (y : {y : ℝ // 0 < y}) (hy : 1 ≤ y.val) :
    ‖initialOutgoingCuspValue Γ C i j E s x y‖ ≤
      Real.exp s.re * (scatteringMatrix Γ C E (s.re : ℂ) i j).re * y.val^(1-s.re) :=
  initial_outgoing_cusp_value_bound_of_initial Γ C i j E hE.1 s hs x hx y hy

#print axioms initial_outgoing_cusp_value_eq_tsum
#print axioms initial_outgoing_cusp_value_bound

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
