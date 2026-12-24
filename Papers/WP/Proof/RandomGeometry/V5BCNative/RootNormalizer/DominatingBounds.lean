import Papers.WP.Proof.RandomGeometry.V5BCNative.RootNormalizer.Integrands

/-! Own uniform domination for the literal native root ratio. Only the fixed
ordinary size upper bound and positive power asymptotic are used; no root
normalizer limit, q moment, RN or TV conclusion is an input. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.RootNormalizer
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor ChildLaw RootEnvelope
open WP.V5.Brownian.BC.Convolution

theorem rootRatio_bound_of_lower [IsProbabilityMeasure ordinaryChildLaw]
    (n : ℕ) (hn : 2≤n) (d : RootDecoration) (c : ℝ) (hc : 0<c) (C : ℝ) (hC : 0≤C)
    (hF : ∀ k, 0<k → ordinaryLeafMass k ≤ ENNReal.ofReal (C*(k:ℝ)^(-((3:ℝ)/2))))
    (hLower : (c/2)*(n:ℝ)^(-((3:ℝ)/2)) ≤ (ordinaryLeafMass n).toReal) :
    rootRatio n d ≤ (2*C*(2:ℝ)^((3:ℝ)/2)/c)*rootPower d := by
  have he : redBit d.1 ≤ n := by have := redBit_le_one d.1; omega
  have hb := attachOrdinaryChildren_power_bound n hn d C hC hF
  rw [attach_size_eq_convolution n d he] at hb
  have hnum := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (by positivity)] at hnum
  have hnum' : (convolutionMass (blackPorts d.1) (n-redBit d.1)).toReal ≤
      (C*(2:ℝ)^((3:ℝ)/2))*rootPower d*(n:ℝ)^(-((3:ℝ)/2)) := by
    calc
      _ ≤ C*(blackPorts d.1:ℝ)^((5:ℝ)/2)*((n-redBit d.1:ℕ):ℝ)^(-((3:ℝ)/2)) := hnum
      _ ≤ C*(blackPorts d.1:ℝ)^((5:ℝ)/2)*
          ((2:ℝ)^((3:ℝ)/2)*(n:ℝ)^(-((3:ℝ)/2))) :=
        mul_le_mul_of_nonneg_left (shifted_power_bound n (redBit d.1) hn (redBit_le_one d.1)) (by positivity)
      _ = _ := by unfold rootPower; ring
  have hf := ENNReal.toReal_pos (ne_of_gt (NativeQ.ordinaryLeafMass_pos n (by omega)))
    (ordinaryLeafMass_ne_top n)
  unfold rootRatio
  apply (div_le_iff₀ hf).mpr
  calc
    _ ≤ (C*(2:ℝ)^((3:ℝ)/2))*rootPower d*(n:ℝ)^(-((3:ℝ)/2)) := hnum'
    _ = ((2*C*(2:ℝ)^((3:ℝ)/2)/c)*rootPower d)*
        ((c/2)*(n:ℝ)^(-((3:ℝ)/2))) := by field_simp [hc.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLower (by have := rootPower_nonneg d; positivity)

theorem exists_eventual_rootRatio_domination [IsProbabilityMeasure ordinaryChildLaw]
    (c : ℝ) (hc : 0<c)
    (hReg : Tendsto (fun n : ℕ => (ordinaryLeafMass n).toReal / (n:ℝ)^(-((3:ℝ)/2))) atTop (𝓝 c))
    (C : ℝ) (hC : 0≤C)
    (hF : ∀ k, 0<k → ordinaryLeafMass k ≤ ENNReal.ofReal (C*(k:ℝ)^(-((3:ℝ)/2)))) :
    ∃ A : ℝ, 0≤A ∧ ∀ᶠ n : ℕ in atTop, ∀ d : RootDecoration, ‖rootRatio n d‖ ≤ A*rootPower d := by
  refine ⟨2*C*(2:ℝ)^((3:ℝ)/2)/c,by positivity,?_⟩
  have hLow := hReg.eventually (eventually_gt_nhds (by linarith : c/2<c))
  filter_upwards [eventually_ge_atTop 2,hLow] with n hn hLower
  intro d
  rw [Real.norm_eq_abs,abs_of_nonneg (rootRatio_nonneg n d)]
  apply rootRatio_bound_of_lower n hn d c hc C hC hF
  have hp : 0<(n:ℝ)^(-((3:ℝ)/2)) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0<n)) _
  exact ((lt_div_iff₀ hp).mp hLower).le

end WP.V5.Brownian.BC.RootNormalizer
