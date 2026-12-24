import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourExtremeTailLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteMarkAreaKernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereAreaTimeSource

/-! Transfer the original contour branch event to the same joint
original finite area and retained leaf sample used in (74). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology UpperHalfPlane ENNReal unitInterval ProbabilityTheory

namespace WP.V5.Brownian.BC
open Common WPQStarClassCoupling
open WP.V5.Local.Representation

private theorem maxExtremeBranchLength_same_shape (s : Shape) (x y : Coordinates s) :
    maxExtremeBranchLength (decode s x) = maxExtremeBranchLength (decode s y) := by
  induction s with
  | nil => rfl
  | node v l r ihl ihr =>
    cases v
    have hRun (b : Bool) :
        extremeBranchLength b (decode (.node () l r) x) =
          extremeBranchLength b (decode (.node () l r) y) :=
      (extremeBranchLength_decode b _ x).trans (extremeBranchLength_decode b _ y).symm
    change max (max (maxExtremeBranchLength (decode l (leftCoordinates l r x)))
      (maxExtremeBranchLength (decode r (rightCoordinates l r x))))
      (max (extremeBranchLength true (decode (.node () l r) x))
        (extremeBranchLength false (decode (.node () l r) x))) = _
    conv_rhs => unfold decode maxExtremeBranchLength
    exact congrArg₂ max
      (congrArg₂ max (ihl (leftCoordinates l r x) (leftCoordinates l r y))
        (ihr (rightCoordinates l r x) (rightCoordinates l r y)))
      (congrArg₂ max (hRun true) (hRun false))

theorem measurable_finiteContour_maxExtremeBranchLength :
    Measurable (fun t : FiniteTree => maxExtremeBranchLength (decode t.1 t.2)) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  change Measurable (fun x : Coordinates s => maxExtremeBranchLength (decode s x))
  simp only [fun x : Coordinates s => maxExtremeBranchLength_same_shape s x 0]
  exact measurable_const

theorem original_fixedSize_max_extreme_branch_mass_vanishes :
    Tendsto (fun N : ℕ => fixedSizeTreeMeasure 0 N
      {t : FiniteTree | originalContourBranchCutoff N ≤ maxExtremeBranchLength (decode t.1 t.2)})
      atTop (𝓝 0) := by
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp original_fixedSize_max_extreme_branch_vanishes
  simp only [Function.comp_def,ENNReal.ofReal_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let := CriticalNormalization.actual_fixedSizeTreeMeasure_probability 0 ⟨le_rfl,Real.pi_pos⟩ n hn
  exact ENNReal.ofReal_toReal (measure_ne_top (fixedSizeTreeMeasure 0 n) _)

/-- The exact bad event keeps the original tree and is negligible under
any joint Markov resampling of that tree, including the original leaf
time and raw area kernel. -/
theorem original_strictFiniteTree_max_extreme_branch_joint_mass_vanishes_along_sizes
    {Ω : ℕ → Type*} {U : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace U]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (size : ℕ → ℕ) (hSizes : Tendsto size atTop atTop)
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hLaw : ∀ n, 0 < size n → (P n).map (tree n) = strictFiniteBCTreeLaw (size n))
    (κ : ∀ n, Kernel (Ω n) U) [∀ n, IsMarkovKernel (κ n)] :
    Tendsto (fun N : ℕ => (P N ⊗ₘ κ N) {w : Ω N × U |
      originalContourBranchCutoff (size N) ≤ maxExtremeBranchLength
        (decode (tree N w.1).val.1 (tree N w.1).val.2)}) atTop (𝓝 0) := by
  apply (original_fixedSize_max_extreme_branch_mass_vanishes.comp hSizes).congr'
  filter_upwards [hSizes.eventually (eventually_gt_atTop (0:ℕ))] with n hn
  let A : Set FiniteTree := {t | originalContourBranchCutoff (size n) ≤ maxExtremeBranchLength (decode t.1 t.2)}
  let T : Ω n → FiniteTree := Subtype.val ∘ tree n
  let E : Set (Ω n) := T ⁻¹' A
  have hA : MeasurableSet A := measurableSet_le measurable_const measurable_finiteContour_maxExtremeBranchLength
  have hT : Measurable T := measurable_subtype_coe.comp (hTree n)
  have hE : MeasurableSet E := hT hA
  have hProd :
      {w : Ω n × U | originalContourBranchCutoff (size n) ≤
        maxExtremeBranchLength (decode (tree n w.1).val.1 (tree n w.1).val.2)} = E ×ˢ (univ : Set U) := by
    ext w
    simp [E,T,A]
  rw [hProd]
  change fixedSizeTreeMeasure 0 (size n) A = _
  rw [Measure.compProd_apply_prod hE MeasurableSet.univ]
  simp only [measure_univ,lintegral_const,one_mul]
  rw [Measure.restrict_apply_univ,←Measure.map_apply hT hA]
  rw [←strictFiniteBCTreeLaw_map_val (size n) hn,←hLaw n hn,Measure.map_map measurable_subtype_coe (hTree n)]


/-- The original natural-size specialization. -/
theorem original_strictFiniteTree_max_extreme_branch_joint_mass_vanishes
    {Ω : ℕ → Type*} {U : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace U]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hLaw : ∀ n > 0, (P n).map (tree n) = strictFiniteBCTreeLaw n)
    (κ : ∀ n, Kernel (Ω n) U) [∀ n, IsMarkovKernel (κ n)] :
    Tendsto (fun N : ℕ => (P N ⊗ₘ κ N) {w : Ω N × U |
      originalContourBranchCutoff N ≤ maxExtremeBranchLength
        (decode (tree N w.1).val.1 (tree N w.1).val.2)}) atTop (𝓝 0) := by
  exact original_strictFiniteTree_max_extreme_branch_joint_mass_vanishes_along_sizes P id tendsto_id tree hTree hLaw κ

/-- The window-length error from a subpower number of original clipped
red visits vanishes at the actual fourth-root distance scale. -/
theorem originalContourBranchCutoff_scaled_log_tendsto (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^(-(1/4):ℝ) *
      (C * ((originalContourBranchCutoff n:ℝ)+1) * Real.log ((n:ℝ)+1))) atTop (𝓝 0) := by
  let B (n : ℕ) := (n:ℝ)+1
  have hB : Tendsto B atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hU : Tendsto (fun n => (48*C)* B n^(-(1/16):ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/16)).comp hB).const_mul (48*C)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU
  · intro n
    have h1 : 1 ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have h₀ : 0 ≤ (n:ℝ)+1 := zero_le_one.trans h1
    exact mul_nonneg (Real.rpow_nonneg h₀ _) (mul_nonneg
      (mul_nonneg hC (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (Real.log_nonneg h1))
  · intro n
    let x := B n
    have hx₁ : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hx : 0 < x := zero_lt_one.trans_le hx₁
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1/16:ℝ))
    rw [Real.log_rpow hx] at hlog
    have hL : Real.log x ≤ 16*x^(1/16:ℝ) := by linarith only [hlog]
    have hExp : (n:ℝ)^(1/8:ℝ) ≤ x^(1/8:ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (by dsimp [x,B]; linarith) (by norm_num)
    have hOne : 1 ≤ x^(1/8:ℝ) := Real.one_le_rpow hx₁ (by norm_num)
    have hCeil := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg n) (1/8:ℝ))
    have hK : (originalContourBranchCutoff n:ℝ)+1 ≤ 3*x^(1/8:ℝ) := by
      unfold originalContourBranchCutoff
      linarith only [hCeil,hExp,hOne]
    change x^(-(1/4):ℝ) * (C * ((originalContourBranchCutoff n:ℝ)+1) * Real.log x)
        ≤ (48*C)*x^(-(1/16):ℝ)
    calc
      _ ≤ x^(-(1/4):ℝ) * (C * (3*x^(1/8:ℝ)) * (16*x^(1/16:ℝ))) := by
        gcongr
        exact Real.log_nonneg hx₁
      _ = _ := by
        calc
          _ = (48*C)*((x^(-(1/4):ℝ)*x^(1/8:ℝ))*x^(1/16:ℝ)) := by ring
          _ = _ := by rw [←Real.rpow_add hx,←Real.rpow_add hx]; norm_num

end WP.V5.Brownian.BC
