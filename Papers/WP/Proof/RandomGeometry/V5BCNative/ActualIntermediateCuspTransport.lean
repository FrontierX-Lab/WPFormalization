import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRadialCoupling
import Papers.WP.Proof.Geometry.ActualUnitCuspDisplacement
import Papers.WP.Proof.Probability.V5ProbabilityTransportStatements

/-! Formula (Y.15) on the original intermediate finite surfaces and its
same-ambient full finite-area Prokhorov comparison. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology

namespace WP.V5.Brownian

open Set Filter Metric MeasureTheory WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.MeasuredGeometry

/-- On the actual intermediate surface, the original mass of every long
transport event is exactly (Y.15), and the original scaled area and its
clipping pushforward have vanishing Prokhorov distance in that same metric. -/
theorem actual_Y15_transport_and_ambient_prokhorov
    (R α : ℝ) (hR : 0 < R) (hα : 0 < α ∧ α < 1)
    (Γ : ℕ → Subgroup SL(2,ℝ)) [∀ n, DiscreteTopology (Γ n)] [∀ n, IsCancelSMul (Γ n) ℍ]
    [∀ n, Fintype (ParabolicCuspClass (Γ n))]
    (o : (n : ℕ) → OrbitSurface (Γ n))
    (hFinite : ∀ n, OrbitSurface.area (Γ n) univ ≠ ⊤)
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hScale : Tendsto L atTop atTop)
    (hCusps : ∀ n, Fintype.card (ParabolicCuspClass (Γ n)) = intermediateSize R α (L n)+1) :
    let X (n : ℕ) := scaledFullAreaProper (Γ n) (o n) (L n) (hL n)
    ∃ (P : (n : ℕ) → ParabolicCuspClass (Γ n) → SL(2,ℝ)) (T : (n : ℕ) → X n → X n),
      (∀ n, Measurable (T n)) ∧
      (∀ n c z, z ∈ horoballStrip 1 1 →
        T n (OrbitSurface.projection (Γ n) (P n c • z)) = physicalHorocyclePoint (Γ n) (P n c) 1 (by norm_num) z.re) ∧
      (∀ n (x : X n), (∀ c, x ∉ OrbitSurface.projection (Γ n) ''
        ((fun z : ℍ => P n c • z) '' horoballStrip 1 1)) → T n x = x) ∧
      (∀ n (ε : ℝ), 0 < ε → (X n).measure {x | ε < dist x (T n x)} =
        ENNReal.ofReal (badTransportMass R α ε (L n))) ∧
      Tendsto (fun n => levyProkhorovDist (X n).measure ((X n).measure.map (T n))) atTop (𝓝 0) := by
  classical
  choose P T hT hVert hId hRange hNearest hArea hNorm using
    fun n => actual_complete_unit_cusp_displacement_tail (Γ n)
  dsimp only
  let X (n : ℕ) := scaledFullAreaProper (Γ n) (o n) (L n) (hL n)
  let b (n : ℕ) := ((vWP * (L n)^4)⁻¹).toNNReal
  have hb (n : ℕ) : 0 < vWP * (L n)^4 := mul_pos AnalyticClosure.actual_vWP_pos (pow_pos (hL n) 4)
  have hMass (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
      (X n).measure {x | ε < dist x (T n x)} = ENNReal.ofReal (badTransportMass R α ε (L n)) := by
    have he : ({x : X n | ε < dist x (T n x)} : Set (OrbitSurface (Γ n))) =
        {x | ε * L n < dist x (T n x)} := by
      ext x
      change ε < (L n)⁻¹ * dist x (T n x) ↔ ε * L n < dist x (T n x)
      rw [←div_eq_inv_mul,lt_div_iff₀ (hL n)]
    have he' : (X n).measure {x | ε < dist x (T n x)} =
        (b n : ℝ≥0∞) * OrbitSurface.area (Γ n) {x | ε*L n < dist x (T n x)} := by
      rw [he]
      exact Measure.smul_apply _ _ _
    rw [he',hArea n _ (mul_nonneg hε.le (hL n).le),hCusps n]
    rw [← ENNReal.ofReal_coe_nnreal,show (b n : ℝ)=(vWP*(L n)^4)⁻¹ from
      Real.coe_toNNReal _ (inv_nonneg.mpr (hb n).le),←ENNReal.ofReal_natCast]
    rw [←ENNReal.ofReal_mul (Nat.cast_nonneg (intermediateSize R α (L n)+1)),
      ←ENNReal.ofReal_mul (inv_nonneg.mpr (hb n).le)]
    congr 1
    simp only [badTransportMass,Nat.cast_add,Nat.cast_one,neg_mul,div_eq_mul_inv]
    ring
  refine ⟨P,T,hT,hVert,hId,hMass,?_⟩
  rw [Metric.tendsto_nhds]
  intro η hη
  let ε := η/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hErr := ((AnalyticClosure.actual_bad_transport_numeric R α ε hR hα hε).2.comp hScale).eventually
    (gt_mem_nhds hε)
  filter_upwards [hErr] with n hn
  let μ := (X n).measure
  let f : X n → X n × X n := fun x => (x,T n x)
  have hf : Measurable f := measurable_id.prodMk (hT n)
  let γ := μ.map f
  let ν : Measure (X n) := μ.map (T n)
  have hμ : IsFiniteMeasure μ := ⟨by
    change (b n : ℝ≥0∞) * OrbitSurface.area (Γ n) univ < ⊤
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.mpr (hFinite n))⟩
  let _ : IsFiniteMeasure μ := hμ
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure γ := Measure.isFiniteMeasure_map _ _
  have hfst : γ.map Prod.fst = μ := by
    change (μ.map f).map Prod.fst = μ
    rw [Measure.map_map measurable_fst hf]
    exact Measure.map_id
  have hsnd : γ.map Prod.snd = ν := by
    change (μ.map f).map Prod.snd = μ.map (T n)
    rw [Measure.map_map measurable_snd hf]
    rfl
  have hBad : γ {p | ε < dist p.1 p.2} ≤ ENNReal.ofReal ε := by
    have hMeas : MeasurableSet {p : X n × X n | ε < dist p.1 p.2} :=
      (isOpen_lt continuous_const (continuous_fst.dist continuous_snd)).measurableSet
    change (μ.map f) _ ≤ _
    rw [Measure.map_apply hf hMeas]
    change (X n).measure {x | ε < dist x (T n x)} ≤ _
    exact (hMass n ε hε).trans_le (ENNReal.ofReal_le_ofReal hn.le)
  have hD := Classical.finite_measure_transport_prokhorov μ ν γ hfst hsnd ε hε hBad
  have hD₀ : 0 ≤ levyProkhorovDist μ ν := ENNReal.toReal_nonneg
  change dist (levyProkhorovDist μ ν) 0 < η
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hD₀]
  exact hD.trans_lt (by dsimp [ε]; linarith)

end WP.V5.Brownian
