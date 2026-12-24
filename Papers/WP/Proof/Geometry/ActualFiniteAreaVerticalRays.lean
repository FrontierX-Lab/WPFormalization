import Papers.WP.Proof.Geometry.ActualNoncyclicVerticalRays
import Papers.WP.Proof.Geometry.ActualIdealTruncation
import Papers.WP.Proof.Geometry.ConnectedThinCurve
import Papers.WP.Proof.Geometry.PrimitiveTailFrontier
import Papers.WP.Proof.Geometry.DirichletCompactLift

/-! A vertical geodesic that eventually avoids the compact truncation
remains in a single primitive cusp lift. Its real endpoint is therefore
one of a countable set of poles. Together with the density argument this
removes the simple vertical rays on the actual finite-area surface. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps
open Set MeasureTheory Filter HyperbolicModel HyperbolicModel.OrbitSurface
open HyperbolicCusps HyperbolicMargulis HyperbolicThin HyperbolicCompactCore
open HyperbolicGaussBonnet HyperbolicDirichlet
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal

private theorem frame_height (A : SL(2, ℝ)) (z : ℍ) :
    (A • z).im = z.im / ((A 1 0 * z.re + A 1 1) ^ 2 + (A 1 0 * z.im) ^ 2) := by
  simp only [MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq,
    Matrix.SpecialLinearGroup.det_mapGL, Units.val_one, abs_one, one_mul]
  simp [UpperHalfPlane.denom, Complex.normSq_apply, sq]

theorem verticalLine_continuous (x b : ℝ) :
    Continuous (fun t : Ioo (0 : ℝ) b => verticalPoint x t.val t.property.1) := by
  apply continuous_induced_rng.mpr
  have he (t : Ioo (0 : ℝ) b) : (verticalPoint x t.val t.property.1 : ℂ) =
      x + (t.val : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [verticalPoint]
  simp only [Function.comp_def, he]
  fun_prop

theorem vertical_pole_denominator (A : SL(2, ℝ)) (x b T : ℝ) (hb : 0 < b) (hT : 0 < T)
    (h : ∀ t : Ioo (0 : ℝ) b, T < (A • verticalPoint x t.val t.property.1).im) :
    A 1 0 * x + A 1 1 = 0 := by
    by_contra hn
    let Q := (A 1 0 * x + A 1 1) ^ 2
    have hq : 0 < Q := sq_pos_of_ne_zero hn
    let y := min b (T * Q) / 2
    have hy : 0 < y := half_pos (lt_min hb (mul_pos hT hq))
    have hyb : y < b := (half_lt_self (lt_min hb (mul_pos hT hq))).trans_le (min_le_left _ _)
    have hyq : y < T * Q :=
      (half_lt_self (lt_min hb (mul_pos hT hq))).trans_le (min_le_right _ _)
    have ht := h ⟨y, hy, hyb⟩
    rw [frame_height] at ht
    change T < y / (Q + (A 1 0 * y) ^ 2) at ht
    rw [lt_div_iff₀ (add_pos_of_pos_of_nonneg hq (sq_nonneg _)), mul_add] at ht
    linarith [mul_nonneg hT.le (sq_nonneg (A 1 0 * y))]
private theorem vertical_pole (A : SL(2, ℝ)) (x b T : ℝ) (hb : 0 < b) (hT : 0 < T)
    (h : ∀ t : Ioo (0 : ℝ) b, T < (A • verticalPoint x t.val t.property.1).im) :
    x = -(A 1 1) / A 1 0 := by
  have he := vertical_pole_denominator A x b T hb hT h
  have hc : A 1 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at he
    have hd := A.property
    rw [Matrix.det_fin_two, h0, he, mul_zero, mul_zero, sub_zero] at hd
    exact zero_ne_one hd
  rw [eq_div_iff hc, mul_comm]
  exact eq_neg_of_add_eq_zero_left he

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The lower endpoint of a primitive cusp in the real chart.
A frame with its pole at infinity never occurs in the escape proof. -/
def verticalCuspEndpoint (c : primitiveParabolics Γ) : ℝ :=
  let A := (actualPrimitiveFrame Γ c.val c.property)⁻¹
  Neg.neg (A 1 1) / A 1 0

private theorem endpoint_of_tail (x b : ℝ) (hb : 0 < b)
    (h : ∀ t : Ioo (0 : ℝ) b, projection Γ (verticalPoint x t.val t.property.1) ∈
      parabolicThinPart Γ (1 / 4)) : x ∈ range (verticalCuspEndpoint Γ) := by
  let X := Ioo (0 : ℝ) b
  let : PreconnectedSpace X :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Ioo : IsPreconnected (Ioo (0 : ℝ) b))
  let F : C(X, ℍ) := ⟨fun t => verticalPoint x t.val t.property.1, verticalLine_continuous x b⟩
  have hsmall (t : X) := exists_primitive_small_mover_at_lift Γ (1 / 4) (F t) (h t)
  have hthin (t : X) : ∃ a : Γ, a ≠ 1 ∧ dist (F t) ((a : SL(2, ℝ)) • F t) < 1 / 2 := by
    obtain ⟨a, ha, hs⟩ := hsmall t
    change dist (F t) ((a : SL(2, ℝ)) • F t) < 2 * (1 / 4) at hs
    exact ⟨a, ha.1, by linarith⟩
  let t₀ : X := ⟨b / 2, half_pos hb, half_lt_self hb⟩
  obtain ⟨a, ha, hs⟩ := hsmall t₀
  have hstay (t : X) : F t ∈ displacementRegion a (1 / 4) := by
    obtain ⟨d, hd, ht⟩ := hsmall t
    have hc : Commute a d := commute_along_connected_thin_curve Γ F hthin t₀ t a d ha.1 hd.1
      (by change dist (F t₀) ((a : SL(2, ℝ)) • F t₀) < 2 * (1 / 4) at hs; linarith)
      (by change dist (F t) ((d : SL(2, ℝ)) • F t) < 2 * (1 / 4) at ht; linarith)
    rcases primitive_parabolic_eq_or_inv_of_commute Γ a d ha.1 ha.2.1 ha.2.2 hd.1 hd.2.2 hc
      with e | e
    · rwa [e] at ht
    · simpa only [e, Subgroup.coe_inv, displacementRegion_inv] using ht
  let P := actualPrimitiveFrame Γ a ha
  let q := actualPrimitivePeriod Γ a ha
  obtain ⟨hq, hframe⟩ := actualPrimitiveFrame_spec Γ a ha
  refine ⟨⟨a, ha⟩, ?_⟩
  change -((P⁻¹) 1 1) / (P⁻¹) 1 0 = x
  symm
  apply vertical_pole P⁻¹ x b (actualHorocycleHeight q (1 / 4)) hb
    (actualHorocycleHeight_pos q _ hq (by norm_num))
  exact fun t =>
    (mem_displacementRegion_iff_actual_height P a q (1 / 4) (by norm_num) hframe (F t)).mp
      (hstay t)

theorem returnsToCompact_of_not_cusp_endpoint (hf : OrbitSurface.area Γ univ ≠ ⊤)
    {x : ℝ} (hx : x ∉ range (verticalCuspEndpoint Γ)) : returnsToCompact Γ x := by
  let C := parabolicTruncation Γ
  let K := dirichletLift Γ UpperHalfPlane.I C
  have hk : IsCompact K :=
    isCompact_dirichletLift Γ _ _ (isCompact_parabolicTruncation Γ hf)
  have he (b : ℝ) (hb : 0 < b) : ∃ t : Ioo (0 : ℝ) b,
      projection Γ (verticalPoint x t.val t.property.1) ∈ C := by
    by_contra hn
    exact hx (endpoint_of_tail Γ x b hb fun t => by
      by_contra hthin
      exact hn ⟨t, hthin⟩)
  choose t ht using fun n : ℕ => he (1 / ((n : ℝ) + 1)) (by positivity)
  let z (n : ℕ) := verticalPoint x (t n).val (t n).property.1
  refine ⟨K, hk, z, fun _ => rfl, ?_, ?_⟩
  · exact squeeze_zero (fun n => (t n).property.1.le) (fun n => (t n).property.2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · intro n
    have hmem : projection Γ (z n) ∈ projection Γ '' K := by
      rw [show K = dirichletLift Γ UpperHalfPlane.I C from rfl,
        projection_image_dirichletLift]
      exact ht n
    obtain ⟨w, hw, hew⟩ := hmem
    obtain ⟨a, ha⟩ := (projection_eq_iff Γ (z n) w).mp hew.symm
    exact ⟨a, a.property, ha.symm ▸ hw⟩

/-- On a complete finite-area quotient the vertical geodesics with
injective projection have zero horizontal (hence horocyclic) measure. -/
theorem verticalInjective_null_of_noncyclic (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (hn : ¬IsCyclic Γ) :
    volume {x | verticalInjective Γ x} = 0 := by
  have h₁ := recurrent_vertical_injective_null_of_noncyclic Γ hn
  have h₂ : volume (range (verticalCuspEndpoint Γ)) = 0 :=
    (Set.countable_range _).measure_zero _
  refine measure_mono_null ?_ (measure_union_null h₁ h₂)
  intro x hx
  by_cases h : x ∈ range (verticalCuspEndpoint Γ)
  · exact Or.inr h
  · exact Or.inl ⟨returnsToCompact_of_not_cusp_endpoint Γ hf h, hx⟩

end WP.Geometry.HyperbolicGaps
