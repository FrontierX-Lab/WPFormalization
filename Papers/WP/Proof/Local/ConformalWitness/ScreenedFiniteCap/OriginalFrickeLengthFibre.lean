import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeFibreTightness
import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Window
import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Error

/-! The compact tail uses the actual independent one-edge Lebesgue factor
of the WP cut integral and its true cusp-first length face. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology BigOperators
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Joint
open WP.V5.Local.Representation WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Local.ConformalWitness.BadCapMultiplicity WP.V5.Stage1.PositivePlanar
open WP.V5.RootRegularity WP.V5.OuterAssembly WP.V5.GenuineChildCut WP.V5.Local.CutSlot WP.V5.CutEdgeReindex

/-- The original positive one-edge variable with its k exact zero
cusp lengths. The sole last length remains the original edge length. -/
def oneWaistLengthFace (k : ℕ) (x : PositiveLengths 1) : LengthFace (k+1) (oneWaistFace k) :=
  ⟨Fin.append (fun _ : Fin k => 0) x.val,by
    refine Fin.addCases ?_ ?_
    · intro i
      exact ⟨fun _ => Fin.append_left _ _ _,fun hi => (hi (mem_range_self i)).elim⟩
    · intro i
      refine ⟨?_,fun _ => by simpa only [Fin.append_right] using x.property i⟩
      rintro ⟨j,he⟩
      have h := congrArg Fin.val he
      simp only [Fin.val_castAdd,Fin.val_natAdd] at h
      omega⟩

private theorem oneWaistLengthFace_last (k : ℕ) (x : PositiveLengths 1) :
    (oneWaistLengthFace k x).val (Fin.last k) = x.val 0 := by
  rw [show Fin.last k = Fin.natAdd k (0 : Fin 1) by rfl]
  change Fin.append (fun _ : Fin k => (0:ℝ)) x.val (Fin.natAdd k (0 : Fin 1)) = x.val 0
  exact Fin.append_right _ _ _

private theorem measurable_oneWaistLengthFace (k : ℕ) : Measurable (oneWaistLengthFace k) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    change Measurable (fun x : PositiveLengths 1 => (Fin.append (fun _ : Fin k => (0:ℝ)) x.val) (Fin.castAdd 1 j))
    simp only [Fin.append_left]
    exact measurable_const
  · intro j
    change Measurable (fun x : PositiveLengths 1 => (Fin.append (fun _ : Fin k => (0:ℝ)) x.val) (Fin.natAdd k j))
    simp only [Fin.append_right]
    exact (measurable_pi_apply j).comp measurable_subtype_coe

private theorem continuous_oneBoundaryEnd (P : WP.PsiTheory) (g k : ℕ) :
    Continuous (oneBoundaryEnd P g k) := by
  have h (i : Fin (k+1)) : Continuous (fun L : ℝ => Fin.append (fun _ : Fin k => (0:ℝ)) (fun _ : Fin 1 => L) i) := by
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [Fin.append_left]
      exact continuous_const
    · intro j
      simp only [Fin.append_right]
      exact continuous_id
  unfold oneBoundaryEnd WP.boundaryVolumeModel
  apply continuous_finsetSum
  intro d _
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  exact ((h i).pow _).div_const _

private theorem continuous_prelimitCapWaistDensity (P : WP.PsiTheory) (g n k : ℕ) :
    Continuous (prelimitCapWaistDensity P g n k) := by
  unfold prelimitCapWaistDensity
  exact (((continuous_const.mul continuous_id).mul
    (continuous_oneBoundaryEnd P 0 k)).mul
    (continuous_oneBoundaryEnd P g (n-k))).div_const _

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}

/-- Uniform compact removal for the original one-edge prelimit density,
integrated against the literal ordered positive-edge Lebesgue measure. -/
theorem actual_fixed_cap_waist_outside_fricke_tight_for_edge_box
    {j : ℕ} {hstable : WP.Stable 0 (j+3)} {ref : ClassicalWPTypeSource SB 0 (j+3) hstable}
    {D : ClassicalBorderedTypeSource ref} (J : JointBorderedTypeSource D (oneWaistFace (j+2)))
    [T2Space (TotalModuli ref.referencePeripheral (oneWaistFace (j+2)))]
    [LocallyCompactSpace (TotalModuli ref.referencePeripheral (oneWaistFace (j+2)))]
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀)
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam)) :
    ∃ σ : ℕ → Set (TotalModuli ref.referencePeripheral (oneWaistFace (j+2))),
      Monotone σ ∧ (∀ i, IsCompact (σ i) ∧ MeasurableSet (σ i)) ∧ (⋃ i, σ i) = univ ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ m in atTop,
        (∫⁻ x, ENNReal.ofReal (prelimitCapWaistDensity P (gs m) (ns m) (j+2) (x.val 0)) *
          ((J.kernel (oneWaistLengthFace (j+2) x) univ)⁻¹ *
           J.kernel (oneWaistLengthFace (j+2) x) (σ i)ᶜ) ∂orderedLengthMeasure 1 L₀) < ε := by
  let f := oneWaistLengthFace (j+2)
  let μ := orderedLengthMeasure 1 L₀
  let ω := μ.map f
  let : IsFiniteMeasure μ := finite_orderedLengthMeasure 1 L₀
  let : IsFiniteMeasure ω := Measure.isFiniteMeasure_map μ f
  have hf : Measurable f := measurable_oneWaistLengthFace (j+2)
  have hLast : Measurable (fun L : LengthFace (j+3) (oneWaistFace (j+2)) => L.val (Fin.last (j+2))) :=
    (measurable_pi_apply _).comp measurable_subtype_coe
  have hBox : ∀ᵐ L ∂ω, L.val (Fin.last (j+2)) ∈ Icc 0 L₀ := by
    apply (ae_map_iff hf.aemeasurable (measurableSet_Icc.preimage hLast)).mpr
    have he : ∀ᵐ x ∂μ, x ∈ physicalBox 1 L₀ := ae_restrict_mem (measurableSet_physicalBox 1 L₀)
    filter_upwards [he] with x hx
    rw [oneWaistLengthFace_last]
    exact ⟨(x.property 0).le,hx 0⟩
  obtain ⟨σ,hMono,hMeas,hExhaust,hTight⟩ :=
    actual_fixed_cap_waist_fricke_density_tight J ω L₀ hL₀ hBox gs ns hs hg lam hlam hd
  refine ⟨σ,hMono,hMeas,hExhaust,?_⟩
  intro ε hε
  filter_upwards [hTight ε hε] with i hi
  filter_upwards [hi] with m hm
  have hWeight := ENNReal.measurable_ofReal.comp
    ((continuous_prelimitCapWaistDensity P (gs m) (ns m) (j+2)).measurable.comp hLast)
  have hNorm := (J.kernel.measurable_coe MeasurableSet.univ).inv.mul
    (J.kernel.measurable_coe (hMeas i).2.compl)
  let ψ (L : LengthFace (j+3) (oneWaistFace (j+2))) :=
    ENNReal.ofReal (prelimitCapWaistDensity P (gs m) (ns m) (j+2) (L.val (Fin.last (j+2)))) *
      ((J.kernel L univ)⁻¹ * J.kernel L (σ i)ᶜ)
  have hψ : Measurable ψ := hWeight.mul hNorm
  change (∫⁻ L, ψ L ∂μ.map f) < ε at hm
  rw [lintegral_map hψ hf] at hm
  simpa only [ψ,oneWaistLengthFace_last,f,μ] using hm

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
