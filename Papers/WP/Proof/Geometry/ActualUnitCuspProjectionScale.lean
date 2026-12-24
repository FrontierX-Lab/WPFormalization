import Papers.WP.Proof.Geometry.ActualUnitCuspDisplacement
import Papers.WP.Proof.Geometry.ActualHyperbolicRadialArea

/-! For unit cusp clipping the original finite-area coupling loses a vanishing
scaled distance, uniformly across the underlying surfaces. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.Geometry.HyperbolicCusps

open Set Metric MeasureTheory Filter HyperbolicModel

/-- The area-uniform root and its canonical vertical projection have
vanishing distance in probability at every diverging length scale. The
exponential bound follows from the disjoint unit-area cusp bodies. -/
theorem actual_unit_cusp_scaled_displacement_tendsto_zero
    (Γ : ℕ → Subgroup SL(2,ℝ)) [∀ n, DiscreteTopology (Γ n)] [∀ n, IsCancelSMul (Γ n) ℍ]
    [∀ n, Fintype (ParabolicCuspClass (Γ n))]
    (hFinite : ∀ n, OrbitSurface.area (Γ n) univ ≠ ⊤)
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hScale : Tendsto L atTop atTop) :
    let μ (n : ℕ) := (OrbitSurface.area (Γ n) univ)⁻¹ • OrbitSurface.area (Γ n)
    ∃ T : (n : ℕ) → OrbitSurface (Γ n) → OrbitSurface (Γ n),
      (∀ n, IsProbabilityMeasure (μ n)) ∧
      (∀ n, Measurable (T n)) ∧
      (∀ n (ε : ℝ), 0 < ε → μ n {x | ε < dist x (T n x) / L n} ≤
        ENNReal.ofReal (Real.exp (-(ε * L n)))) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {x | ε < dist x (T n x) / L n}) atTop (𝓝 0) := by
  classical
  choose P T hT hVert hId hRange hNearest hMass hTail using fun n => actual_complete_unit_cusp_displacement_tail (Γ n)
  dsimp only
  let μ (n : ℕ) := (OrbitSurface.area (Γ n) univ)⁻¹ • OrbitSurface.area (Γ n)
  let A (n : ℕ) := OrbitSurface.area (Γ n) univ
  let m (n : ℕ) := (Fintype.card (ParabolicCuspClass (Γ n)) : ℝ≥0∞)
  have hA (n : ℕ) : A n ≠ 0 := by
    let o := OrbitSurface.projection (Γ n) UpperHalfPlane.I
    exact (lt_of_lt_of_le (OrbitSurface.area_closedBall_pos (Γ n) o (by norm_num : (0:ℝ)<1))
      (measure_mono (Set.subset_univ _))).ne'
  have hC (n : ℕ) : m n ≤ A n := by
    have h := hMass n 0 le_rfl
    rw [neg_zero,Real.exp_zero,ENNReal.ofReal_one,mul_one] at h
    dsimp only [m,A]
    rw [←h]
    exact measure_mono (Set.subset_univ _)
  have hProb (n : ℕ) : IsProbabilityMeasure (μ n) := ⟨by
    change (A n)⁻¹ * A n = 1
    exact ENNReal.inv_mul_cancel (hA n) (hFinite n)⟩
  have hB (n : ℕ) (ε : ℝ) (hε : 0 < ε) : μ n {x | ε < dist x (T n x) / L n} ≤
      ENNReal.ofReal (Real.exp (-(ε * L n))) := by
    have he : {x | ε < dist x (T n x) / L n} = {x | ε * L n < dist x (T n x)} :=
      Set.ext (fun x => lt_div_iff₀ (hL n))
    rw [he]
    calc
      _ = m n * ENNReal.ofReal (Real.exp (-(ε*L n))) / A n := hTail n _ (mul_nonneg hε.le (hL n).le)
      _ = ((A n)⁻¹ * m n) * ENNReal.ofReal (Real.exp (-(ε*L n))) := by
        rw [div_eq_mul_inv]
        ac_rfl
      _ ≤ ((A n)⁻¹ * A n) * ENNReal.ofReal (Real.exp (-(ε*L n))) := by
        gcongr
        exact hC n
      _ = _ := by rw [ENNReal.inv_mul_cancel (hA n) (hFinite n),one_mul]
  refine ⟨T,hProb,hT,hB,?_⟩
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => zero_le) (fun n => hB n ε hε)
  have hE : Tendsto (fun n => -(ε * L n)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (hScale.const_mul_atTop hε)
  simpa only [ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (Real.tendsto_exp_atBot.comp hE)

end WP.Geometry.HyperbolicCusps
