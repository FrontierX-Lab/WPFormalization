import Papers.WP.Proof.Local.MarkedSpatialBilinear

/-! Summable third and fourth moment error bounds for finite linear tests. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open OrdinarySpatialCylinder

variable {J : Type} [Fintype J]

theorem weighted_sum_pow (b x : J → ℝ) (r : ℕ) :
    |∑ j, b j * x j| ^ (r+1) ≤ (∑ j, |b j|) ^ (r+1) * ∑ j, |x j| ^ (r+1) := by
  cases isEmpty_or_nonempty J with
  | inl => simp
  | inr h =>
    obtain ⟨k,hk,hm⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|)
      Finset.univ_nonempty
    have hu : |∑ j, b j * x j| ≤ (∑ j, |b j|) * |x k| := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun j hj => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hm j hj) (abs_nonneg _)
    refine (pow_le_pow_left₀ (abs_nonneg _) hu (r+1)).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => |x j| ^ (r+1)) (fun j _ => by positivity) hk)
      (by positivity)

theorem edge_integrable_abs (r : ℕ) (u : List ℕ) (z : Site)
    (hz : ordinaryMarkedOffspringWeight z.2 ≠ 0) :
    Integrable (fun x => |edge u z x| ^ (r+1)) (actualMarkedOrdinaryDisplacementLaw z.2) := by
  unfold edge
  cases peel u z.1 with
  | nil => simp [ordinarySpatialFirstEdge]
  | cons j p =>
    by_cases hj : j < z.2.1
    · simpa only [ordinarySpatialFirstEdge,hj,dite_eq_left] using
        slotPower_integrable r z.2 hz ⟨j,hj⟩
    · simp [hj,ordinarySpatialFirstEdge]

theorem site_power (b : J → ℝ) (p : J → List ℕ) (z : Site)
    (hz : ordinaryMarkedOffspringWeight z.2 ≠ 0) (r : ℕ) :
    Integrable (fun x : ℝ => |x| ^ (r+1)) (markedSiteLaw b p z) ∧
      (∫ x, |x| ^ (r+1) ∂markedSiteLaw b p z) ≤
        (∑ j, |b j|) ^ (r+1) * ∑ j, siteMoment r (p j) z := by
  let μ := actualMarkedOrdinaryDisplacementLaw z.2
  let F := pathFirstEdges b (markedPathTail p z.1) (k := z.2.1)
  have hf : Measurable F := measurable_pathFirstEdges _ _ _
  let G (j : J) (x : Fin z.2.1 → ℝ) := |edge (p j) z x| ^ (r+1)
  have hi (j : J) : Integrable (G j) μ := edge_integrable_abs r (p j) z hz
  let c := (∑ j, |b j|) ^ (r+1)
  have hI : Integrable (fun x => c * ∑ j, G j x) μ :=
    (integrable_finsetSum _ (fun j _ => hi j)).const_mul c
  have hbound (x : Fin z.2.1 → ℝ) : |F x| ^ (r+1) ≤ c * ∑ j, G j x := by
    rw [show F x = _ from linear_site b p z x]
    exact weighted_sum_pow b (fun j => edge (p j) z x) r
  have hA : AEStronglyMeasurable (fun x : ℝ => |x| ^ (r+1)) (μ.map F) :=
    (measurable_id.abs.pow_const _).aestronglyMeasurable
  unfold markedSiteLaw markedEdgeLaw
  constructor
  · apply (integrable_map_measure hA hf.aemeasurable).mpr
    apply hI.mono' (hA.comp_aemeasurable hf.aemeasurable)
    filter_upwards with x
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hbound x
  · rw [integral_map hf.aemeasurable hA]
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) hI
      (ae_of_all _ hbound)).trans ?_
    rw [integral_const_mul,integral_finsetSum _ (fun j _ => hi j)]
    simp only [siteMoment_eq]; exact le_rfl

theorem site_error (b : J → ℝ) (p : J → List ℕ) (z : Site)
    (hz : ordinaryMarkedOffspringWeight z.2 ≠ 0) :
    let μ := markedSiteLaw b p z
    let c := ∑ j, |b j|
    (∫ x, |x|^3 ∂μ)/2 + ((∫ x, x^2 ∂μ)/2)^2 ≤
      c^3 * (∑ j, siteMoment 2 (p j) z) / 2 +
      c^4 * (∑ j, siteMoment 3 (p j) z) / 4 := by
  intro μ c
  let : IsProbabilityMeasure μ := markedEdge_probability b p _ _ hz
  have hi : Integrable (fun x : ℝ => x^2) μ := by
    simpa only [show (1 : ℕ)+1 = 2 from rfl,sq_abs] using (site_power b p z hz 1).1
  have he (x : ℝ) : (x^2)^2 = |x|^4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl,pow_mul,sq_abs]
  have hq : Integrable (fun x : ℝ => (x^2)^2) μ := by
    simp_rw [he]
    exact (site_power b p z hz 3).1
  have hj := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le
    (continuous_id.pow _).continuousOn isClosed_Ici
    (ae_of_all _ fun x => sq_nonneg x) hi hq
  change (∫ x, x^2 ∂μ)^2 ≤ ∫ x, (x^2)^2 ∂μ at hj
  simp_rw [he] at hj
  apply add_le_add (div_le_div_of_nonneg_right (site_power b p z hz 2).2 (by norm_num))
  rw [div_pow,show (2:ℝ)^2 = 4 by norm_num]
  exact div_le_div_of_nonneg_right (hj.trans (site_power b p z hz 3).2) (by norm_num)

theorem path_linear_moment (s : MarkedSpatialShape) (p : J → List ℕ) (r : ℕ) :
    (∑ i : Fin (s.sites []).length, ∑ j, siteMoment r (p j) ((s.sites []).get i)) =
      ∑ j, s.pathMoment r (p j) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pathMoment,← List.sum_ofFn]
  congr 1
  conv_rhs => rw [← List.ofFn_get (s.sites []),List.map_ofFn]
  rfl

theorem linear_normal_error (s : MarkedSpatialShape)
    (hs : originalOrdinaryMarkedWordLaw {s.code} ≠ 0) (b : J → ℝ)
    (p : J → List ℕ) :
    let c := ∑ j, |b j|
    ‖s.mean (markedPathTest b p) [] -
      (Real.exp (-(quadratic b (fun j k => s.pathCov (p j) (p k)) / 2)) : ℂ)‖ ≤
      c^3 * (∑ j, s.pathMoment 2 (p j)) / 2 +
      c^4 * (∑ j, s.pathMoment 3 (p j)) / 4 := by
  intro c
  rw [← variance_quadratic s b p hs]
  apply (s.normal_error hs b p []).trans
  apply (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => site_error b p _ (s.site_positive [] hs i))).trans
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div,
    ← Finset.mul_sum,← Finset.mul_sum,path_linear_moment,path_linear_moment]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
