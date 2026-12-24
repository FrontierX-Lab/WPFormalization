import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourSmallAngleLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourOriginalBranchLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.GlobalNonobtuse

/-! Small original angles disappear at the cutoff used for the
unscaled logarithmic length estimate of each clipped contour edge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology ProbabilityTheory

namespace WP.V5.Brownian.BC
open Common CoefficientRoot CyclicReroot WP.V5.Brownian.BC.Geometry VertexRoot WPQStarClassCoupling

def originalContourAngleCutoff (n : ℕ) : ℝ := Real.pi/((n:ℝ)+1)^3

theorem originalContourAngleCutoff_pos (n : ℕ) : 0 < originalContourAngleCutoff n := by
  unfold originalContourAngleCutoff
  positivity

/-- On the actual finite carrier, the absence of a small angular mark
supplies all the requested original metric-geometry angle bounds. -/
theorem actual_vertexAngles_ge_of_not_small (ε : ℝ) (t : FiniteTree)
    (h : t ∉ originalContourSmallAngleEvent ε) (v : Vertex (.inl t)) (ab : ℝ×ℝ)
    (hv : vertexAngles (.inl t) v = some ab) :
    ε ≤ ab.1 ∧ ε ≤ ab.2 ∧ ε ≤ Real.pi-(ab.1+ab.2) := by
  let E := (vertexPartitionEquiv t.1).trans (vertexIndexEquiv t)
  obtain ⟨i,hi⟩ := E.surjective v
  rcases i with i | i
  · have ht := actual_vertexAngles_cubic t i
    change vertexAngles (.inl t) (E (Sum.inl i)) = some (cubicAngles t.1 t.2 i) at ht
    rw [hi,hv,Option.some.injEq] at ht
    rw [ht]
    obtain ⟨h₁,h₂,h₃⟩ := actual_cubicAngles_gt_of_not_small ε t h i
    exact ⟨h₁.le,h₂.le,h₃.le⟩
  · have ht := actual_vertexAngles_leaf t i
    change vertexAngles (.inl t) (E (Sum.inr i)) = none at ht
    rw [hi,hv] at ht
    cases ht

/-- The original fixed-size angular law makes the chosen small-angle
exception negligible. Its proof uses the original conditioning atom. -/
theorem original_fixedSize_small_angle_vanishes :
    Tendsto (fun n : ℕ => (fixedSizeTreeMeasure 0 n).real
      (originalContourSmallAngleEvent (originalContourAngleCutoff n))) atTop (𝓝 0) := by
  obtain ⟨C,hC,hTail⟩ := fixedSizeTreeMeasure_original_small_angle_bound
  obtain ⟨c,hc,hAtom⟩ := original_critical_size_atom_lower_three_halves
  let K := 2*C.toReal*Real.pi/c
  have hUpper : Tendsto (fun n : ℕ => K*(n:ℝ)^(-(1/2):ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop).const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) ?_
  filter_upwards [hAtom,eventually_gt_atTop (0:ℕ)] with n hLower hn
  let m := (criticalTreeMeasure 0).real {t : FiniteTree | t.1.numLeaves = n}
  let ε := originalContourAngleCutoff n
  have hθ : (0:ℝ) ∈ Ico 0 Real.pi := ⟨le_rfl,Real.pi_pos⟩
  have hx : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hx' : 0 < (n:ℝ)+1 := by positivity
  have hε : 0 < ε := originalContourAngleCutoff_pos n
  have hAtom_pos : 0 < c*(n:ℝ)^(-3/2:ℝ) := mul_pos hc (Real.rpow_pos_of_pos hx _)
  have hm : 0 < m := hAtom_pos.trans_le hLower
  have hInv : m⁻¹ ≤ (n:ℝ)^(3/2:ℝ)/c := by
    have h := (inv_le_inv₀ hm hAtom_pos).mpr hLower
    rw [mul_inv,show (-3/2:ℝ) = -(3/2:ℝ) by ring,Real.rpow_neg hx.le,inv_inv,div_eq_mul_inv,mul_comm] at h
    exact h
  have hCount : ((2*n-1:ℕ):ℝ) ≤ 2*(n:ℝ) := by
    exact_mod_cast (Nat.sub_le (2*n) 1)
  have hCutoff : ε ≤ Real.pi/(n:ℝ)^3 := by
    unfold ε originalContourAngleCutoff
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  have hMassFinite := CriticalNormalization.actual_critical_size_probability_positive_finite 0 hθ n hn
  have hRhs : (criticalTreeMeasure 0 {t : FiniteTree | t.1.numLeaves = n})⁻¹ *
      ((2*n-1:ℕ):ℝ≥0∞) * (C*ENNReal.ofReal ε) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hMassFinite.1.ne') (ENNReal.natCast_ne_top _))
      (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
  have h := ENNReal.toReal_mono hRhs (hTail ε 0 hθ n hn)
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hε.le] at h
  calc
    _ ≤ m⁻¹ * ((2*n-1:ℕ):ℝ) * (C.toReal*ε) := h
    _ ≤ ((n:ℝ)^(3/2:ℝ)/c) * (2*(n:ℝ)) * (C.toReal*(Real.pi/(n:ℝ)^3)) := by
      gcongr
    _ = K*(n:ℝ)^(-(1/2):ℝ) := by
      let x := (n:ℝ)
      change x^(3/2:ℝ)/c*(2*x)*(C.toReal*(Real.pi/x^3)) = K*x^(-(1/2):ℝ)
      have hPow : x^(3/2:ℝ)*x*(x^3)⁻¹ = x^(-(1/2):ℝ) := by
        have hI : (x^3)⁻¹ = x^(-(3:ℝ)) := by
          rw [Real.rpow_neg hx.le]
          congr 1
          exact (Real.rpow_natCast x 3).symm
        calc
          _ = x^(3/2:ℝ)*x^(1:ℝ)*x^(-(3:ℝ)) := by rw [Real.rpow_one,hI]
          _ = _ := by
            rw [←Real.rpow_add hx,←Real.rpow_add hx]
            congr 1
            norm_num
      dsimp only [K]
      calc
        _ = (2*C.toReal*Real.pi/c)*(x^(3/2:ℝ)*x*(x^3)⁻¹) := by
          simp only [div_eq_mul_inv]
          ring
        _ = _ := by rw [hPow]

/-- The same event is negligible on any actual joint sample extending
the strict original fixed-size angular tree by a Markov kernel. -/
theorem original_strictFiniteTree_small_angle_joint_mass_vanishes_along_sizes
    {Ω : ℕ → Type*} {U : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace U]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (size : ℕ → ℕ) (hSizes : Tendsto size atTop atTop)
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hLaw : ∀ n, 0 < size n → (P n).map (tree n) = strictFiniteBCTreeLaw (size n))
    (κ : ∀ n, Kernel (Ω n) U) [∀ n, IsMarkovKernel (κ n)] :
    Tendsto (fun n : ℕ => (P n ⊗ₘ κ n) {w : Ω n × U |
      (tree n w.1).val ∈ originalContourSmallAngleEvent (originalContourAngleCutoff (size n))}) atTop (𝓝 0) := by
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (original_fixedSize_small_angle_vanishes.comp hSizes)
  simp only [Function.comp_def,ENNReal.ofReal_zero] at h
  apply h.congr'
  filter_upwards [hSizes.eventually (eventually_gt_atTop (0:ℕ))] with n hn
  let A := originalContourSmallAngleEvent (originalContourAngleCutoff (size n))
  let T : Ω n → FiniteTree := Subtype.val ∘ tree n
  let E : Set (Ω n) := T ⁻¹' A
  let := CriticalNormalization.actual_fixedSizeTreeMeasure_probability 0 ⟨le_rfl,Real.pi_pos⟩ (size n) hn
  change ENNReal.ofReal (fixedSizeTreeMeasure 0 (size n) A).toReal = _
  rw [ENNReal.ofReal_toReal (measure_ne_top (fixedSizeTreeMeasure 0 (size n)) A)]
  have hA : MeasurableSet A := measurableSet_originalContourSmallAngleEvent _
  have hT : Measurable T := measurable_subtype_coe.comp (hTree n)
  have hE : MeasurableSet E := hT hA
  have hProd : {w : Ω n × U | (tree n w.1).val ∈ A} = E ×ˢ (univ : Set U) := by
    ext w
    simp [E,T]
  change fixedSizeTreeMeasure 0 (size n) A = (P n ⊗ₘ κ n) {w | (tree n w.1).val ∈ A}
  rw [hProd,Measure.compProd_apply_prod hE MeasurableSet.univ]
  simp only [measure_univ,lintegral_const,one_mul]
  rw [Measure.restrict_apply_univ,←Measure.map_apply hT hA,
    ←strictFiniteBCTreeLaw_map_val (size n) hn,←hLaw n hn,Measure.map_map measurable_subtype_coe (hTree n)]


/-- The original natural-size specialization. -/
theorem original_strictFiniteTree_small_angle_joint_mass_vanishes
    {Ω : ℕ → Type*} {U : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace U]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hLaw : ∀ n > 0, (P n).map (tree n) = strictFiniteBCTreeLaw n)
    (κ : ∀ n, Kernel (Ω n) U) [∀ n, IsMarkovKernel (κ n)] :
    Tendsto (fun n : ℕ => (P n ⊗ₘ κ n) {w : Ω n × U |
      (tree n w.1).val ∈ originalContourSmallAngleEvent (originalContourAngleCutoff n)}) atTop (𝓝 0) := by
  exact original_strictFiniteTree_small_angle_joint_mass_vanishes_along_sizes P id tendsto_id tree hTree hLaw κ

/-- The true clipped-path error is negligible at the actual
fourth-root scaling. The angular cutoff yields exactly 6 log(n+1)
as the uniform bound per clipped original edge. -/
theorem original_contour_clipped_path_error_tendsto :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^(-(1/4):ℝ) *
      ((2*(originalContourBranchCutoff n:ℝ)+6)*(2*Real.log (Real.pi/originalContourAngleCutoff n))+1))
      atTop (𝓝 0) := by
  let x (n : ℕ) := (n:ℝ)+1
  have hx : ∀ n, 0 < x n := by intro n; dsimp [x]; positivity
  have hBase : Tendsto x atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hRpow : Tendsto (fun n => (x n)^(-(1/4):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp hBase
  have hUpper := (originalContourBranchCutoff_scaled_log_tendsto 36 (by norm_num)).add hRpow
  rw [add_zero] at hUpper
  have hAngle (n : ℕ) : Real.pi/originalContourAngleCutoff n = (x n)^3 := by
    change Real.pi/(Real.pi/(x n)^3) = (x n)^3
    field_simp [Real.pi_ne_zero,(hx n).ne']
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
  · intro n
    have hOne : 1 ≤ x n := le_add_of_nonneg_left (Nat.cast_nonneg n)
    change 0 ≤ (x n)^(-(1/4):ℝ)*
      ((2*(originalContourBranchCutoff n:ℝ)+6)*(2*Real.log (Real.pi/originalContourAngleCutoff n))+1)
    rw [hAngle n,Real.log_pow]
    exact mul_nonneg (Real.rpow_nonneg (hx n).le _) (by
      have := Real.log_nonneg hOne
      positivity)
  · intro n
    have hOne : 1 ≤ x n := le_add_of_nonneg_left (Nat.cast_nonneg n)
    change (x n)^(-(1/4):ℝ)*
      ((2*(originalContourBranchCutoff n:ℝ)+6)*(2*Real.log (Real.pi/originalContourAngleCutoff n))+1) ≤ _
    rw [hAngle n,Real.log_pow]
    have hL : 0 ≤ Real.log (x n) := Real.log_nonneg hOne
    have hC : (2*(originalContourBranchCutoff n:ℝ)+6)*(2*(3*Real.log (x n))) ≤
        36*((originalContourBranchCutoff n:ℝ)+1)*Real.log (x n) := by
      have hK : 0 ≤ (originalContourBranchCutoff n:ℝ) := Nat.cast_nonneg _
      nlinarith only [mul_nonneg hK hL]
    change (x n)^(-(1/4):ℝ)*((2*(originalContourBranchCutoff n:ℝ)+6)*
        (2*(3*Real.log (x n)))+1) ≤
      (x n)^(-(1/4):ℝ)*(36*((originalContourBranchCutoff n:ℝ)+1)*Real.log (x n))+
        (x n)^(-(1/4):ℝ)
    rw [mul_add,mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_left hC (Real.rpow_nonneg (hx n).le _)) le_rfl

end WP.V5.Brownian.BC
