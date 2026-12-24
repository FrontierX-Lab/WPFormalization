import Papers.WP.Proof.RandomGeometry.V5BCNative.RootEnvelope.PowerBound

/-! Integrating the PROVED actual finite-root K^(5/2) envelope. The native
q and its K moment are literal fixed measures/statistics; no normalizer
asymptotic, exponential tail or desired limit is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.RootEnvelope
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor ChildLaw

def rootFiveHalvesMoment : ℝ≥0∞ :=
  ∫⁻ d : RootDecoration, ENNReal.ofReal ((blackPorts d.1:ℝ)^((5:ℝ)/2)) ∂rootDecorationQ

theorem measurable_root_fivehalves :
    Measurable (fun d : RootDecoration => ENNReal.ofReal ((blackPorts d.1:ℝ)^((5:ℝ)/2))) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  change Measurable (fun _ : Coordinates p.shape × PatchRootMark p =>
    ENNReal.ofReal ((blackPorts p:ℝ)^((5:ℝ)/2)))
  exact measurable_const

theorem shifted_power_bound (n epsilon : ℕ) (hn : 2 ≤ n) (he : epsilon ≤ 1) :
    ((n-epsilon:ℕ):ℝ)^(-((3:ℝ)/2)) ≤
      (2:ℝ)^((3:ℝ)/2)*(n:ℝ)^(-((3:ℝ)/2)) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
  have hN : n ≤ 2*(n-epsilon) := by omega
  have hR : (n:ℝ) ≤ 2*((n-epsilon:ℕ):ℝ) := by exact_mod_cast hN
  have hd : (n:ℝ)/2 ≤ ((n-epsilon:ℕ):ℝ) := by linarith
  calc
    _ ≤ ((n:ℝ)/2)^(-((3:ℝ)/2)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hd (by norm_num)
    _ = _ := by
      rw [Real.div_rpow hnR.le (by positivity),
        Real.rpow_neg (by positivity : (0:ℝ) ≤ 2),div_inv_eq_mul]
      ring

theorem attachOrdinaryChildren_power_bound [IsProbabilityMeasure ordinaryChildLaw]
    (n : ℕ) (hn : 2 ≤ n) (d : RootDecoration) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ k, 0 < k → ordinaryLeafMass k ≤ ENNReal.ofReal (C*(k:ℝ)^(-((3:ℝ)/2)))) :
    attachOrdinaryChildren d {f | forestLeafCount f = n} ≤
      ENNReal.ofReal (C*(blackPorts d.1:ℝ)^((5:ℝ)/2)*
        ((n-redBit d.1:ℕ):ℝ)^(-((3:ℝ)/2))) := by
  have hm : Measurable (fun c : FiniteChildren d.1 => (⟨d.1,(d.2,c)⟩ : FiniteForestSeed)) :=
    (WP.V5.BC.measurable_sigma_inclusion d.1).comp (measurable_const.prodMk measurable_id)
  rw [attachOrdinaryChildren,Measure.map_apply hm (measurableSet_forestSize n)]
  exact root_array_power_bound n hn d C hC hf

theorem rootNormalizer_le_power_moment [IsProbabilityMeasure ordinaryChildLaw]
    (n : ℕ) (hn : 2 ≤ n) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ k, 0 < k → ordinaryLeafMass k ≤ ENNReal.ofReal (C*(k:ℝ)^(-((3:ℝ)/2)))) :
    rootNormalizer n ≤ ENNReal.ofReal
      (C*(2:ℝ)^((3:ℝ)/2)*(n:ℝ)^(-((3:ℝ)/2))) * rootFiveHalvesMoment := by
  rw [rootNormalizer,finiteForestLaw,Measure.bind_apply (measurableSet_forestSize n)
    measurable_attachOrdinaryChildren.aemeasurable]
  calc
    _ ≤ ∫⁻ d : RootDecoration, ENNReal.ofReal (C*(blackPorts d.1:ℝ)^((5:ℝ)/2)*
        ((n-redBit d.1:ℕ):ℝ)^(-((3:ℝ)/2))) ∂rootDecorationQ :=
      lintegral_mono (fun d => attachOrdinaryChildren_power_bound n hn d C hC hf)
    _ ≤ ∫⁻ d : RootDecoration,
        ENNReal.ofReal (C*(2:ℝ)^((3:ℝ)/2)*(n:ℝ)^(-((3:ℝ)/2))) *
          ENNReal.ofReal ((blackPorts d.1:ℝ)^((5:ℝ)/2)) ∂rootDecorationQ := by
      apply lintegral_mono
      intro d
      change ENNReal.ofReal (C*(blackPorts d.1:ℝ)^((5:ℝ)/2)*
        ((n-redBit d.1:ℕ):ℝ)^(-((3:ℝ)/2))) ≤
        ENNReal.ofReal (C*(2:ℝ)^((3:ℝ)/2)*(n:ℝ)^(-((3:ℝ)/2))) *
          ENNReal.ofReal ((blackPorts d.1:ℝ)^((5:ℝ)/2))
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h := mul_le_mul_of_nonneg_left (shifted_power_bound n (redBit d.1) hn (redBit_le_one d.1))
        (by positivity : 0 ≤ C*(blackPorts d.1:ℝ)^((5:ℝ)/2))
      convert h using 1 <;> ring
    _ = _ := by
      rw [lintegral_const_mul _ measurable_root_fivehalves]
      rfl

theorem expectedChildren_le_rootFiveHalvesMoment : expectedChildren ≤ rootFiveHalvesMoment := by
  apply lintegral_mono
  intro d
  change (blackPorts d.1:ℝ≥0∞) ≤ ENNReal.ofReal ((blackPorts d.1:ℝ)^((5:ℝ)/2))
  rw [← ENNReal.ofReal_natCast (blackPorts d.1)]
  apply ENNReal.ofReal_le_ofReal
  apply Real.self_le_rpow_of_one_le
  · exact_mod_cast (Nat.succ_le_iff.mpr (blackPorts_pos d.1))
  · norm_num

theorem expectedChildren_ne_top_of_fivehalves (hm : rootFiveHalvesMoment ≠ ∞) : expectedChildren ≠ ∞ := by
  intro h
  have he := expectedChildren_le_rootFiveHalvesMoment
  rw [h] at he
  exact hm (top_le_iff.mp he)

end WP.V5.Brownian.BC.RootEnvelope
