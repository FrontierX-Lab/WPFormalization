import Papers.WP.Proof.Local.SamplingCounting.Kernel
import Papers.WP.Proof.Local.ConformalWitness.NativeGeodesicDichotomy

/-! The original Poincaré series defines a Borel event on the actual
Chabauty state space of the local surface laws. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

open Set MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal

namespace WP.V5.Local.ConformalWitness

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.SamplingCounting

private theorem nativePoincareTerm_measurable (z : ℍ) :
    Measurable (fun g : PSL2 => ENNReal.ofReal (Real.exp (-dist z (g • z)))) :=
  (Real.continuous_exp.comp
    ((continuous_const.dist (continuous_id.smul continuous_const) :
      Continuous (fun g : PSL2 => dist z (g • z))).neg)).measurable.ennreal_ofReal

/-- The literal nonnegative Poincaré series at an actual lift of the root.
The extended value records divergence. -/
def nativePoincareMass (Γ : SurfaceGroup) (z : ℍ) : ℝ≥0∞ :=
  ∫⁻ g : PSL2, ENNReal.ofReal (Real.exp (-dist z (g • z))) ∂subgroupCounting Γ.val

/-- The existing Borel kernel of the actual deck-group point process
gives the measurable series, including its value at infinity. -/
theorem native_poincareMass_measurable (z : ℍ) :
    Measurable (fun Γ : SurfaceGroup => nativePoincareMass Γ z) :=
  (Measure.measurable_lintegral (nativePoincareTerm_measurable z)).comp measurable_subgroupCounting

private theorem native_deck_count_map (Γ : SurfaceGroup) :
    (Measure.count : Measure (Deck Γ)).map Subtype.val = subgroupCounting Γ.val := by
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs,
    Measure.count_apply (hs.preimage measurable_subtype_coe),subgroupCounting_apply _ _ hs]
  congr 1
  exact Set.encard_congr
    { toFun := fun g => ⟨g.val.val,g.val.property,g.property⟩
      invFun := fun g => ⟨⟨g.val,g.property.1⟩,g.property.2⟩
      left_inv := by rintro ⟨⟨g,hg⟩,hs⟩; rfl
      right_inv := by rintro ⟨g,hg,hs⟩; rfl }

theorem native_poincareMass_eq_tsum (Γ : SurfaceGroup) (z : ℍ) :
    nativePoincareMass Γ z =
      ∑' γ : Deck Γ, ENNReal.ofReal (Real.exp (-dist z ((γ : PSL2) • z))) := by
  rw [nativePoincareMass,← native_deck_count_map Γ,
    lintegral_map (nativePoincareTerm_measurable z) measurable_subtype_coe,lintegral_count]

theorem native_poincareMass_finite_iff_summable (Γ : SurfaceGroup) (z : ℍ) :
    nativePoincareMass Γ z ≠ ⊤ ↔
      Summable (fun γ : Deck Γ => Real.exp (-dist z ((γ : PSL2) • z))) := by
  let f (γ : Deck Γ) : ℝ≥0 :=
    ⟨Real.exp (-dist z ((γ : PSL2) • z)),(Real.exp_pos _).le⟩
  have hF (γ : Deck Γ) : ENNReal.ofReal (Real.exp (-dist z ((γ : PSL2) • z))) = (f γ : ℝ≥0∞) :=
    @ENNReal.ofReal_coe_nnreal (f γ)
  rw [native_poincareMass_eq_tsum]
  simp_rw [hF]
  exact ENNReal.tsum_coe_ne_top_iff_summable.trans NNReal.summable_coe.symm

/-- Root-lift independence of summability in the very same effective
Fuchsian group, using ordinary hyperbolic distances. -/
theorem native_poincare_summable_basepoint_iff (Γ : SurfaceGroup) (z w : ℍ) :
    Summable (fun γ : Deck Γ => Real.exp (-dist z ((γ : PSL2) • z))) ↔
      Summable (fun γ : Deck Γ => Real.exp (-dist w ((γ : PSL2) • w))) := by
  have hBound (a b : ℍ) (γ : Deck Γ) : Real.exp (-dist b ((γ : PSL2) • b)) ≤
      Real.exp (2*dist a b)*Real.exp (-dist a ((γ : PSL2) • a)) := by
    let g : PSL2 := γ
    rw [← Real.exp_add]
    apply Real.exp_monotone
    have h1 := dist_triangle a b (g • a)
    have h2 := dist_triangle b (g • b) (g • a)
    rw [(isometry_smul ℍ g).dist_eq,dist_comm b a] at h2
    exact (show -dist b (g • b) ≤ 2*dist a b + -dist a (g • a) by linarith only [h1,h2])
  exact ⟨fun h => (h.mul_left _).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (hBound z w),
    fun h => (h.mul_left _).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (hBound w z)⟩

/-- The almost-sure geodesic conclusion is a genuine Borel event
on the original subgroup states, under the exact classical criterion. -/
theorem measurableSet_native_geodesic_ergodic_of_HTS
    (z : ℍ) (hHTS : ∀ Γ, NativeHopfTsujiSullivanAt Γ z) :
    MeasurableSet {Γ | nativeGeodesicFlowErgodic Γ} := by
  have he : {Γ | nativeGeodesicFlowErgodic Γ} =
      {Γ : SurfaceGroup | nativePoincareMass Γ z = ⊤} := by
    ext Γ
    change nativeGeodesicFlowErgodic Γ ↔ nativePoincareMass Γ z = ⊤
    exact (hHTS Γ).trans (not_congr (native_poincareMass_finite_iff_summable Γ z).symm) |>.trans not_ne_iff
  rw [he]
  exact measurableSet_eq_fun (native_poincareMass_measurable z) measurable_const

end WP.V5.Local.ConformalWitness
