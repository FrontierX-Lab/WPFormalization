import Papers.WP.Proof.Geometry.ActualModifiedArea.PointedRootLimit
import Papers.WP.Proof.Local.ConformalWitness.DenseEndpoint.NormalizedMixtures

/-! The N.2 mixture argument for the same original finite WP surface
area and filled observation used in (N.5). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

universe u v w z y

namespace WP.V5.Spectral.ModifiedArea
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea
open WP.V5.Geometry.ConformalNormal
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.DenseEndpoint

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A₀ : AmbientRealization H}
  {hc : CompleteAmbient A₀} {SB : SourceBundle A₀ hc}
  (W : ClassicalWPSource SB) {Ω : Type y} [MeasurableSpace Ω]

theorem new_filled_root_mass {n : ℕ} (hs : WP.Stable 0 n)
    (S : ∀ X : G.Moduli 0 n (fun _ => 0), FilledWPSphere W hs X → Ω)
    (hS : MeasurableFilledState W hs S) (X : G.Moduli 0 n (fun _ => 0)) :
    newFilledRootKernel W hs S X univ = wpModifiedArea W hs X := by
  let C := (W.typeData 0 n hs).sourceCusps X
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledWPSphere W hs X) := borel _
  let : BorelSpace (FilledWPSphere W hs X) := ⟨rfl⟩
  change Measure.map (S X) (areaMeasure (actualWeight C)) univ = _
  rw [Measure.map_apply (hS X) MeasurableSet.univ, preimage_univ]
  rfl

private theorem new_filled_root_mass_ne_zero_ne_top {n : ℕ} (hn : 3 ≤ n) (hs : WP.Stable 0 n)
    (S : ∀ X : G.Moduli 0 n (fun _ => 0), FilledWPSphere W hs X → Ω)
    (hS : MeasurableFilledState W hs S) (X : G.Moduli 0 n (fun _ => 0)) :
    newFilledRootKernel W hs S X univ ≠ 0 ∧ newFilledRootKernel W hs S X univ ≠ ⊤ := by
  rw [new_filled_root_mass W hs S hS X]
  refine ⟨(lt_of_lt_of_le ?_ (wp_modified_area_lower W hs X)).ne', ?_⟩
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact ENNReal.ofReal_pos.mpr (mul_pos capLowerMass_positive hn')
  · rw [wpModifiedArea_eq]
    exact modified_area_finite ((W.typeData 0 n hs).sourceCusps X)

/-- The individual q_M from the actual filled sphere and its new
area, observed by the same root map as (N.5). -/
def wpUniformNewRootLaw {n : ℕ} (hn : 3 ≤ n) (hs : WP.Stable 0 n)
    (S : ∀ X : G.Moduli 0 n (fun _ => 0), FilledWPSphere W hs X → Ω)
    (hS : MeasurableFilledState W hs S) (X : G.Moduli 0 n (fun _ => 0)) : ProbabilityMeasure Ω :=
  uniformNewRootLaw (newFilledRootKernel W hs S)
    (new_filled_root_mass_ne_zero_ne_top W hn hs S hS) X

/-- The actual regularized area diverges along every deterministic
sequence of the spheres whose cusp counts diverge. -/
theorem wp_regularized_area_tendsto_top
    (hs : ∀ k : ℕ, WP.Stable 0 (k+3)) (k : ℕ → ℕ)
    (X : ∀ j, G.Moduli 0 (k j+3) (fun _ => 0)) (hk : Tendsto k atTop atTop) :
    Tendsto (fun j => wpModifiedArea W (hs (k j)) (X j)) atTop (𝓝 ⊤) := by
  have hCast : Tendsto (fun j => (k j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  have hLinear : Tendsto (fun j => capLowerMass * ((k j : ℝ) + 3)) atTop atTop :=
    Tendsto.const_mul_atTop capLowerMass_positive (tendsto_atTop_add_const_right _ 3 hCast)
  apply tendsto_nhds_top_mono (ENNReal.tendsto_ofReal_atTop.comp hLinear)
  apply Eventually.of_forall
  intro j
  simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat] using
    wp_modified_area_lower W (hs (k j)) (X j)

variable (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) (Slices : ClassicalBorderedSlices W)
  [MetricSpace Ω] [BorelSpace Ω] [BorelSpace (ProbabilityMeasure Ω)]
  [HasOuterApproxClosed (ProbabilityMeasure Ω)]
  [FirstCountableTopology (ProbabilityMeasure Ω)] [T2Space (ProbabilityMeasure Ω)]
  [FirstCountableTopology (ProbabilityMeasure (ProbabilityMeasure Ω))]

variable (hs : ∀ k : ℕ, WP.Stable 0 (k+3))
  (S : ∀ (k : ℕ) (X : G.Moduli 0 (k+3) (fun _ => 0)), FilledWPSphere W (hs k) X → Ω)
  (hS : ∀ k, MeasurableFilledState W (hs k) (S k))
  (hOld : ∀ k, AEMeasurable (oldFilledRootKernel W (hs k) (S k)) (wpProbability G 0 (k+3)))
  (hNew : ∀ k, AEMeasurable (newFilledRootKernel W (hs k) (S k)) (wpProbability G 0 (k+3)))

/-- Uniform deterministic area-root laws on the actual WP spheres
produce a new-area subsequential limit and transfer its null events
to the known old-area limit.
The compactness and deterministic conformal input are separated from
the genuine WP averaging and the proved (N.5) comparison. -/
theorem exists_wp_filled_root_limits_null_of_deterministic_new_limits
    {C : Set (ProbabilityMeasure Ω)} (hC : IsCompact C)
    (hKC : ∀ k X, wpUniformNewRootLaw W (by omega : 3 ≤ k+3) (hs k) (S k) (hS k) X ∈ C)
    (ν : ProbabilityMeasure Ω)
    (hν : Tendsto (wpOldRootProbability W hs S hS hOld) atTop (𝓝 ν))
    {B : Set Ω} (hB : ∀ μ : ProbabilityMeasure Ω, NullMeasurableSet B (μ : Measure Ω))
    (hDet : ∀ (k : ℕ → ℕ) (X : ∀ j, G.Moduli 0 (k j+3) (fun _ => 0)) (q : ProbabilityMeasure Ω),
      Tendsto (fun j => wpModifiedArea W (hs (k j)) (X j)) atTop (𝓝 ⊤) →
      Tendsto (fun j => wpUniformNewRootLaw W (by omega : 3 ≤ k j+3)
        (hs (k j)) (S (k j)) (hS (k j)) (X j)) atTop (𝓝 q) →
      (q : Measure Ω) B = 0) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure Ω), StrictMono φ ∧
      Tendsto (wpNewRootProbability W T MI Slices hs S hS hNew ∘ φ) atTop (𝓝 μ) ∧
      (μ : Measure Ω) B = 0 ∧ (ν : Measure Ω) B = 0 := by
  let wp (k : ℕ) : ProbabilityMeasure (G.Moduli 0 (k+3) (fun _ => 0)) :=
    ⟨wpProbability G 0 (k+3), WP.V5.CoefficientsVolume.actual_wp_probability P G 0
      (k+3) (hs k) (by omega)⟩
  let V (k : ℕ) := newFilledRootKernel W (hs k) (S k)
  have hMass (k : ℕ) (X : G.Moduli 0 (k+3) (fun _ => 0)) :
      V k X univ = wpModifiedArea W (hs k) X :=
    new_filled_root_mass W (hs k) (S k) (hS k) X
  have hPos (k : ℕ) : (∫⁻ X, V k X univ ∂(wp k : Measure _)) ≠ 0 := by
    have hLower := lintegral_mono (μ := (wp k : Measure _)) (wp_modified_area_lower W (hs k))
    rw [lintegral_const, measure_univ, mul_one] at hLower
    have hN : 0 < ((k+3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k+3 by omega)
    have h := (ENNReal.ofReal_pos.mpr (mul_pos capLowerMass_positive hN)).trans_le hLower
    simpa only [hMass] using h.ne'
  obtain ⟨D, _, hD⟩ := wpModifiedArea_sphere_lintegral_bound W T MI Slices
  have hFin (k : ℕ) : (∫⁻ X, V k X univ ∂(wp k : Measure _)) ≠ ⊤ := by
    simp_rw [hMass]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hD (k+3) (by omega) (hs k))
  have hNewLaw (k : ℕ) :
      (wpNewRootProbability W T MI Slices hs S hS hNew k : Measure Ω) =
        (∫⁻ X, V k X univ ∂(wp k : Measure _))⁻¹ •
          ((wp k : Measure _).bind (V k)) := by
    simp_rw [hMass]
    rfl
  obtain ⟨φ,μ,hφ,hμ,hμB⟩ := exists_dense_endpoint_new_root_limit_null_of_aemeasurable_volume
    (fun k => G.Moduli 0 (k+3) (fun _ => 0)) wp V hNew
    (fun k => new_filled_root_mass_ne_zero_ne_top W (by omega) (hs k) (S k) (hS k))
    hPos hFin hC hKC _ hNewLaw hB
    (fun k X q hk hq => hDet k X q (wp_regularized_area_tendsto_top W hs k X hk) hq)
  refine ⟨φ,μ,hφ,hμ,hμB,?_⟩
  exact wp_filled_root_weak_absolute_continuity_along W T MI Slices hs S hS hOld hNew
    φ ν μ (hν.comp hφ.tendsto_atTop) hμ hμB

/-- Uniform deterministic area-root laws on the actual WP spheres
imply the same support property for both simultaneous old/new limits.
The compactness and deterministic conformal input are separated from
the genuine WP averaging and the proved (N.5) comparison. -/
theorem wp_filled_root_limits_null_of_deterministic_new_limits
    {C : Set (ProbabilityMeasure Ω)} (hC : IsCompact C)
    (hKC : ∀ k X, wpUniformNewRootLaw W (by omega : 3 ≤ k+3) (hs k) (S k) (hS k) X ∈ C)
    (ν μ : ProbabilityMeasure Ω)
    (hν : Tendsto (wpOldRootProbability W hs S hS hOld) atTop (𝓝 ν))
    (hμ : Tendsto (wpNewRootProbability W T MI Slices hs S hS hNew) atTop (𝓝 μ))
    {B : Set Ω} (hB : MeasurableSet B)
    (hDet : ∀ (k : ℕ → ℕ) (X : ∀ j, G.Moduli 0 (k j+3) (fun _ => 0)) (q : ProbabilityMeasure Ω),
      Tendsto (fun j => wpModifiedArea W (hs (k j)) (X j)) atTop (𝓝 ⊤) →
      Tendsto (fun j => wpUniformNewRootLaw W (by omega : 3 ≤ k j+3)
        (hs (k j)) (S (k j)) (hS (k j)) (X j)) atTop (𝓝 q) →
      (q : Measure Ω) B = 0) :
    (μ : Measure Ω) B = 0 ∧ (ν : Measure Ω) B = 0 := by
  obtain ⟨φ,μ',hφ,hLim,hμB,hνB⟩ := exists_wp_filled_root_limits_null_of_deterministic_new_limits
    W T MI Slices hs S hS hOld hNew hC hKC ν hν (fun _ => hB.nullMeasurableSet) hDet
  have he : μ = μ' := tendsto_nhds_unique (hμ.comp hφ.tendsto_atTop) hLim
  exact ⟨he.symm ▸ hμB,hνB⟩

end WP.V5.Spectral.ModifiedArea
