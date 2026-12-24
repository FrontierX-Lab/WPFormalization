import Papers.WP.Proof.Geometry.ActualModifiedArea.SourceBounds
import Papers.WP.Proof.Geometry.ActualModifiedArea.RootDomination

/-! Displayed (N.5) on the same finite WP law. The new root integral is
normalized by the mean total area, exactly the area-biased mixture. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

universe u v w z

namespace WP.V5.Spectral.ModifiedArea
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.FilledWeightArea WP.V5.Geometry.ConformalNormal
open WP.V5.Local.ConformalWitness.CuspDiskFamily

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) {n : ℕ} (hs : WP.Stable 0 n)

abbrev FilledWPSphere (X : G.Moduli 0 n (fun _ => 0)) :=
  FilledPoint ((W.typeData 0 n hs).sourceCusps X).lift.group

/-- Average the original old-area test over roots of the same filled object,
using old hyperbolic area, before applying the deterministic normalization. -/
def oldRootTest (F : ∀ X : G.Moduli 0 n (fun _ => 0), FilledWPSphere W hs X → ℝ≥0∞)
    (X : G.Moduli 0 n (fun _ => 0)) : ℝ≥0∞ :=
  let C := (W.typeData 0 n hs).sourceCusps X
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledWPSphere W hs X) := borel _
  ∫⁻ p, F X p ∂oldFilledMeasure C

/-- Same original filled object and same test, now using the genuine
new smooth area. Its WP integral uses the area-biased normalization. -/
def newRootTest (F : ∀ X : G.Moduli 0 n (fun _ => 0), FilledWPSphere W hs X → ℝ≥0∞)
    (X : G.Moduli 0 n (fun _ => 0)) : ℝ≥0∞ :=
  let C := (W.typeData 0 n hs).sourceCusps X
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledWPSphere W hs X) := borel _
  ∫⁻ p, F X p ∂areaMeasure (actualWeight C)

/-- The deterministic normalization of the old-root test is the total
mass of its actual old (pushforward to the filled carrier) area law. -/
theorem wp_old_filled_mass (X : G.Moduli 0 n (fun _ => 0)) :
    let C := (W.typeData 0 n hs).sourceCusps X
    let := C.discrete
    let := C.free
    let : MeasurableSpace (FilledWPSphere W hs X) := borel _
    oldFilledMeasure C univ = ENNReal.ofReal (2*Real.pi*((n:ℝ)-2)) := by
  let C := (W.typeData 0 n hs).sourceCusps X
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledWPSphere W hs X) := borel _
  let : BorelSpace (FilledWPSphere W hs X) := ⟨rfl⟩
  change oldFilledMeasure C univ = _
  rw [oldFilledMeasure,Measure.map_apply (continuous_oldPoint C.lift.group).measurable MeasurableSet.univ,
    preimage_univ,source_lift_total_area W hs X]
  congr 1
  push_cast
  ring

private lemma inverse_sphere_area_mul_le (n : ℕ) (hn : 3 ≤ n) (k : ℝ) (hk : 0 ≤ k) :
    (ENNReal.ofReal (2 * Real.pi * ((n : ℝ)-2)))⁻¹ * ENNReal.ofReal (k*n) ≤
      ENNReal.ofReal (3*k/(2*Real.pi)) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let V := 2 * Real.pi * ((n : ℝ)-2)
  have hV : 0 < V := mul_pos (by positivity) (by linarith)
  change (ENNReal.ofReal V)⁻¹ * ENNReal.ofReal (k*n) ≤ _
  rw [←ENNReal.ofReal_inv_of_pos hV,←ENNReal.ofReal_mul (inv_nonneg.mpr hV.le)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm V⁻¹,←div_eq_mul_inv]
  apply (div_le_iff₀ hV).mpr
  have he : (3*k/(2*Real.pi))*V=3*k*((n:ℝ)-2) := by
    dsimp only [V]
    field_simp
  rw [he]
  calc
    _ ≤ k * (3*((n:ℝ)-2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hk
    _ = _ := by ring

variable (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  (Slices : ClassicalBorderedSlices W)

include MI Slices in
/-- The actual averaged root bias comparison (N.5) before any pointed
limit. The source-cusp error is uniform in the total cusp count, and the
new area bias uses the expectation of the actual smooth area. -/
theorem wp_filled_root_test_domination :
    ∃ E : ℝ, 0 < E ∧ ∀ τ : ℝ, 0 ≤ τ → ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 3 ≤ n →
    ∀ hs : WP.Stable 0 n,
    ∀ F : ∀ X : G.Moduli 0 n (fun _ => 0), FilledWPSphere W hs X → ℝ≥0∞,
    (∀ X p, F X p ≤ 1) →
      (ENNReal.ofReal (2*Real.pi*((n:ℝ)-2)))⁻¹ *
        (∫⁻ X, oldRootTest W hs F X ∂wpProbability G 0 n) ≤
      ENNReal.ofReal B *
        ((∫⁻ X, wpModifiedArea W hs X ∂wpProbability G 0 n)⁻¹ *
          ∫⁻ X, newRootTest W hs F X ∂wpProbability G 0 n) +
        ENNReal.ofReal (E * Real.exp (-τ)) := by
  obtain ⟨C,hC,hmean⟩ := wpModifiedArea_sphere_mean_bound W T MI Slices
  refine ⟨3*capCircumference/(2*Real.pi),by positivity [capCircumference_pos],?_⟩
  intro τ hτ
  obtain ⟨D,hD,hdepth⟩ := old_filled_test_le_scaled_at_depth τ hτ
  refine ⟨D*(3*C/(2*Real.pi)),by positivity,?_⟩
  intro n hn hs F hF
  let : IsProbabilityMeasure (wpProbability G 0 n) :=
    WP.V5.CoefficientsVolume.actual_wp_probability P G 0 n hs (by omega)
  let μ := wpProbability G 0 n
  let V := ENNReal.ofReal (2*Real.pi*((n:ℝ)-2))
  let Aμ := ∫⁻ X, wpModifiedArea W hs X ∂μ
  let J := ∫⁻ X, newRootTest W hs F X ∂μ
  let I := ∫⁻ X, oldRootTest W hs F X ∂μ
  let B := ENNReal.ofReal D
  let E := ENNReal.ofReal ((n:ℝ)*capCircumference*Real.exp (-τ))
  have hI : I ≤ B*J+E := by
    dsimp only [I,J]
    calc
      _ ≤ ∫⁻ X, B * newRootTest W hs F X + E ∂μ := by
        apply lintegral_mono
        intro X
        exact hdepth _ _ ((W.typeData 0 n hs).sourceCusps X) (F X) (hF X)
      _ = _ := by
        rw [lintegral_add_right _ measurable_const,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const,measure_univ,mul_one]
  have hμ := wpModifiedArea_sphere_lintegral_eq W hs (hmean n hn hs).1
  have hA : Aμ ≤ ENNReal.ofReal (C*n) :=
    hμ.trans_le (ENNReal.ofReal_le_ofReal (hmean n hn hs).2)
  have hAfin : Aμ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA
  have hApos : 0 < Aμ := by
    have hlow : ENNReal.ofReal (capLowerMass*n) ≤ Aμ := by
      calc
        _ = ∫⁻ _X, ENNReal.ofReal (capLowerMass*n) ∂μ := by simp [μ]
        _ ≤ _ := lintegral_mono (fun X => wp_modified_area_lower W hs X)
    exact (ENNReal.ofReal_pos.mpr (mul_pos capLowerMass_positive (by positivity))).trans_le hlow
  have hJ : J = Aμ * (Aμ⁻¹ * J) := by
    rw [←mul_assoc,ENNReal.mul_inv_cancel hApos.ne' hAfin,one_mul]
  have hBA : V⁻¹*B*Aμ ≤ ENNReal.ofReal (D*(3*C/(2*Real.pi))) := by
    calc
      _ = B*(V⁻¹*Aμ) := by ring
      _ ≤ B * ENNReal.ofReal (3*C/(2*Real.pi)) :=
        mul_le_mul' le_rfl ((mul_le_mul' le_rfl hA).trans (inverse_sphere_area_mul_le n hn C hC.le))
      _ = _ := (ENNReal.ofReal_mul hD.le).symm
  have hE : V⁻¹ * E ≤ ENNReal.ofReal (3*capCircumference/(2*Real.pi)*Real.exp (-τ)) := by
    have h := inverse_sphere_area_mul_le n hn (capCircumference*Real.exp (-τ))
      (by positivity [capCircumference_pos])
    have harg : (n:ℝ)*capCircumference*Real.exp (-τ) =
        (capCircumference*Real.exp (-τ))*(n:ℝ) := by ring
    have hres : 3*(capCircumference*Real.exp (-τ))/(2*Real.pi) =
        3*capCircumference/(2*Real.pi)*Real.exp (-τ) := by ring
    dsimp only [V,E]
    rw [harg,←hres]
    exact h
  change V⁻¹*I ≤ _ * (Aμ⁻¹*J) + _
  calc
    _ ≤ V⁻¹*(B*J+E) := mul_le_mul' le_rfl hI
    _ = V⁻¹*B*Aμ*(Aμ⁻¹*J)+V⁻¹*E := by
      rw [mul_add]
      nth_rw 1 [hJ]
      ac_rfl
    _ ≤ _ := add_le_add (mul_le_mul' hBA le_rfl) hE

end WP.V5.Spectral.ModifiedArea
