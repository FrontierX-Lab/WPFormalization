import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalFrickeLengthFibre

/-! The marked fixed-type intensity on the genuine positive-waist WP family.
The conditional measure in the prelimit and the limit is the same
fixed-length, cusp-first bordered WP probability measure. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option warningAsError true
open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Joint
open WP.V5.Local.Representation WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Local.ConformalWitness.BadCapMultiplicity WP.V5.CutEdgeReindex WP.V5.Local.CutSlot
open WP.V5.OuterAssembly WP.V5.GenuineChildCut WP.V5.RootRegularity

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  {j : ℕ} {hsCap : WP.Stable 0 (j + 3)}
  {R : ClassicalWPTypeSource SB 0 (j + 3) hsCap} {D : ClassicalBorderedTypeSource R}

local notation "Face" => LengthFace (j + 3) (oneWaistFace (j + 2))
local notation "Marks" => TotalModuli R.referencePeripheral (oneWaistFace (j + 2))

/-- The original conditional WP mark measure at the given cusp-first face. -/
def originalCapMarkMeasure (J : JointBorderedTypeSource D (oneWaistFace (j + 2)))
    (L : Face) : Measure Marks :=
  (J.kernel L univ)⁻¹ • J.kernel L

private theorem original_cap_mark_mass
    (J : JointBorderedTypeSource D (oneWaistFace (j + 2))) (L : Face) :
    J.kernel L univ = G.wpMeasure 0 (j + 3) L.val univ := by
  rw [J.kernel_at,
    Measure.map_apply (measurable_moduliSlice R.referencePeripheral L) MeasurableSet.univ,
    preimage_univ, ← D.measure_map L.val L.nonnegative,
    Measure.map_apply (D.toOriginal L.val L.nonnegative).measurable MeasurableSet.univ,
    preimage_univ]

/-- The normalized mark measure is precisely the pushforward of normalized
WP on the given original bordered moduli slice. -/
theorem original_cap_mark_measure_eq_wp
    (J : JointBorderedTypeSource D (oneWaistFace (j + 2))) (L : Face) :
    originalCapMarkMeasure J L =
      (((G.wpMeasure 0 (j + 3) L.val univ)⁻¹) • G.wpMeasure 0 (j + 3) L.val).map
        ((moduliSlice R.referencePeripheral L) ∘ (D.toOriginal L.val L.nonnegative).symm) := by
  let f := moduliSlice R.referencePeripheral L
  let e := D.toOriginal L.val L.nonnegative
  have hf : Measurable f := measurable_moduliSlice R.referencePeripheral L
  rw [originalCapMarkMeasure, original_cap_mark_mass,
    Measure.map_smul _ (hf.comp e.symm.measurable).aemeasurable,
    ← D.measure_map L.val L.nonnegative, Measure.map_map (hf.comp e.symm.measurable) e.measurable,
    J.kernel_at]
  congr 2
  funext X
  simp [f, e]

theorem original_cap_mark_measure_probability
    (J : JointBorderedTypeSource D (oneWaistFace (j + 2))) (L : Face) :
    IsProbabilityMeasure (originalCapMarkMeasure J L) := by
  have hCusp := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 (j + 3) hsCap (by omega)
  rw [WP.Geometry.cuspVolume_eq_volumeModel P G 0 (j + 3) hsCap] at hCusp
  have hLower : WP.volumeModel P 0 (j + 3) ≤ WP.boundaryVolumeModel P 0 (j + 3) L.val := by
    let z : Fin (j + 3) → ℕ := fun _ => 0
    have hz : z ∈ WP.degreeTuples 0 (j + 3) := (WP.mem_degreeTuples_iff _ _ _).2 (by simp [z])
    calc
      _ = WP.mixedBracket P 0 (List.ofFn z) * WP.boundaryDegreeWeight (j + 3) L.val z := by
        have hWeight : WP.boundaryDegreeWeight (j + 3) L.val z = 1 := by
          simp [z, WP.boundaryDegreeWeight]
        rw [hWeight, mul_one]
        simp only [z, WP.volumeModel, List.ofFn_const]
      _ ≤ _ := Finset.single_le_sum
        (fun d _ => mul_nonneg
          (WP.RandomGeometry.general_planar_mixedBracket_nonneg P 0 (j + 3) (by omega) d)
          (WP.boundaryDegreeWeight_nonneg (j + 3) L.val d)) hz
  have hWp : 0 < wpVolume G 0 (j + 3) L.val := by
    rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G 0 (j + 3) L.val hsCap L.nonnegative]
    exact hCusp.trans_le hLower
  have hPos : G.wpMeasure 0 (j + 3) L.val univ ≠ 0 := by
    intro hz
    simp [wpVolume, hz] at hWp
  refine ⟨?_⟩
  rw [originalCapMarkMeasure, Measure.smul_apply, smul_eq_mul, original_cap_mark_mass,
    ENNReal.inv_mul_cancel hPos (G.finite_volume 0 (j + 3) L.val hsCap L.nonnegative)]

private theorem measurable_actual_one_waist_face (k : ℕ) :
    Measurable (oneWaistLengthFace k) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro a
    change Measurable (fun x : PositiveLengths 1 =>
      Fin.append (fun _ : Fin k => (0 : ℝ)) x.val (Fin.castAdd 1 a))
    simp only [Fin.append_left]
    exact measurable_const
  · intro a
    change Measurable (fun x : PositiveLengths 1 =>
      Fin.append (fun _ : Fin k => (0 : ℝ)) x.val (Fin.natAdd k a))
    simp only [Fin.append_right]
    exact (measurable_pi_apply a).comp measurable_subtype_coe

/-- Original conditional cap probabilities with the true single positive
waist as their parameter. -/
def originalCapMarkKernel (J : JointBorderedTypeSource D (oneWaistFace (j + 2))) :
    Kernel (PositiveLengths 1) Marks where
  toFun x := originalCapMarkMeasure J (oneWaistLengthFace (j + 2) x)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [originalCapMarkMeasure, Measure.smul_apply, smul_eq_mul]
    exact ((J.kernel.measurable_coe MeasurableSet.univ).inv.mul
      (J.kernel.measurable_coe hs)).comp (measurable_actual_one_waist_face (j + 2))

instance originalCapMarkKernel_isMarkov
    (J : JointBorderedTypeSource D (oneWaistFace (j + 2))) :
    IsMarkovKernel (originalCapMarkKernel J) :=
  ⟨fun x => original_cap_mark_measure_probability J (oneWaistLengthFace (j + 2) x)⟩

/-- The length density and its normalized true WP conditional law give the
joint intensity measure. The same kernel may be used before and after the
density limit. -/
def originalCapMarkedIntensity (J : JointBorderedTypeSource D (oneWaistFace (j + 2)))
    (L₀ : ℝ) (density : ℝ → ℝ) : Measure (PositiveLengths 1 × Marks) :=
  ((orderedLengthMeasure 1 L₀).withDensity (fun x => ENNReal.ofReal (density (x.val 0)))).compProd
    (originalCapMarkKernel J)

/-- A full bounded marked test, with the true independent one-edge
Lebesgue measure. The mark can depend on the positive waist itself. -/
def originalCapMarkedIntegral (J : JointBorderedTypeSource D (oneWaistFace (j + 2)))
    (L₀ : ℝ) (density : ℝ → ℝ) (test : PositiveLengths 1 × Marks → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (density (x.val 0)) *
    (∫⁻ X, test (x, X) ∂originalCapMarkMeasure J (oneWaistLengthFace (j + 2) x))
      ∂orderedLengthMeasure 1 L₀

/-- The genuine marked intensity integrates precisely by conditioning on
the actual waist length. -/
theorem lintegral_originalCapMarkedIntensity
    (J : JointBorderedTypeSource D (oneWaistFace (j + 2))) (L₀ : ℝ) (density : ℝ → ℝ)
    (hd : Measurable (fun x : PositiveLengths 1 => density (x.val 0)))
    (test : PositiveLengths 1 × Marks → ℝ≥0∞) (hTest : Measurable test)
    (hFinite : ∫⁻ x, ENNReal.ofReal (density (x.val 0)) ∂orderedLengthMeasure 1 L₀ ≠ ⊤) :
    (∫⁻ q, test q ∂originalCapMarkedIntensity J L₀ density) =
      originalCapMarkedIntegral J L₀ density test := by
  let μ := orderedLengthMeasure 1 L₀
  let w (x : PositiveLengths 1) := ENNReal.ofReal (density (x.val 0))
  have hw : Measurable w := ENNReal.measurable_ofReal.comp hd
  let : IsFiniteMeasure (μ.withDensity w) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hFinite.lt_top⟩
  change ∫⁻ q, test q ∂(μ.withDensity w).compProd (originalCapMarkKernel J) = _
  rw [Measure.lintegral_compProd hTest, lintegral_withDensity_eq_lintegral_mul μ hw
    (hTest.lintegral_kernel_prod_right' (κ := originalCapMarkKernel J))]
  rfl

private theorem ofReal_le_add_of_abs_sub_le {a b δ : ℝ} (h : |a - b| ≤ δ) :
    ENNReal.ofReal a ≤ ENNReal.ofReal b + ENNReal.ofReal δ := by
  exact (ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp h).2] : a ≤ b + δ)).trans
    ENNReal.ofReal_add_le

/-- Uniform compact-length convergence for bounded Borel tests of the joint
waist and true WP cap mark. The formula uses the same conditional WP fibre
on both sides, including for tests depending jointly on shape and length. -/
theorem actual_fixed_cap_marked_intensity_uniform
    (J : JointBorderedTypeSource D (oneWaistFace (j + 2)))
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ m in atTop, ∀ test : PositiveLengths 1 × Marks → ℝ≥0∞,
      Measurable test → (∀ q, test q ≤ C) →
      |(originalCapMarkedIntegral J L₀
          (prelimitCapWaistDensity P (gs m) (ns m) (j + 2)) test).toReal -
        (originalCapMarkedIntegral J L₀ (localCapWaistDensity P G lam j) test).toReal| ≤
          δ * C.toReal * (orderedLengthMeasure 1 L₀ univ).toReal := by
  let μ := orderedLengthMeasure 1 L₀
  let : IsFiniteMeasure μ := finite_orderedLengthMeasure 1 L₀
  have hBox : ∀ᵐ x ∂μ, x.val 0 ∈ Icc 0 L₀ := by
    have hb : ∀ᵐ x ∂μ, x ∈ physicalBox 1 L₀ :=
      ae_restrict_mem (measurableSet_physicalBox 1 L₀)
    filter_upwards [hb] with x hx
    exact ⟨(x.property 0).le, hx 0⟩
  let ρ := localCapWaistDensity P G lam j
  obtain ⟨B,hB⟩ := (isCompact_Icc.image_of_continuousOn
    ((local_cap_waist_density_continuousOn P G lam hlam.le j).mono
      (Icc_subset_Ici_self : Icc 0 L₀ ⊆ Ici 0))).bddAbove
  filter_upwards [actual_fixed_cap_waist_density_uniform P G gs ns hs hg lam hlam hd j L₀ hL₀ δ hδ]
    with m hm test _ hTest
  let ρm := prelimitCapWaistDensity P (gs m) (ns m) (j + 2)
  let V (x : PositiveLengths 1) :=
    ∫⁻ X, test (x, X) ∂originalCapMarkMeasure J (oneWaistLengthFace (j + 2) x)
  have hV (x : PositiveLengths 1) : V x ≤ C := by
    let : IsProbabilityMeasure (originalCapMarkMeasure J (oneWaistLengthFace (j + 2) x)) :=
      original_cap_mark_measure_probability J _
    exact (lintegral_mono (fun X => hTest (x, X))).trans_eq (by simp)
  let I (a : ℝ → ℝ) := ∫⁻ x, ENNReal.ofReal (a (x.val 0)) * V x ∂μ
  let E := ENNReal.ofReal δ * C
  have hE : E ≠ ⊤ := (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hC)).ne
  have hErr : E * μ univ ≠ ⊤ :=
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hE) (measure_lt_top μ univ)).ne
  have hCompare (a b : ℝ → ℝ)
      (hab : ∀ L ∈ Icc 0 L₀, |a L - b L| ≤ δ) : I a ≤ I b + E * μ univ := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (b (x.val 0)) * V x + E ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hBox] with x hx
        calc
          _ ≤ (ENNReal.ofReal (b (x.val 0)) + ENNReal.ofReal δ) * V x :=
            mul_le_mul_of_nonneg_right (ofReal_le_add_of_abs_sub_le (hab _ hx)) zero_le
          _ ≤ _ := by
            rw [add_mul]
            exact add_le_add_right (mul_le_mul_of_nonneg_left (hV x) zero_le) _
      _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const]
  have hIq : I ρ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal B * C * μ univ) ?_ ?_
    · exact (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hC))
        (measure_lt_top μ univ)).ne
    · rw [← lintegral_const (μ := μ)]
      apply lintegral_mono_ae
      filter_upwards [hBox] with x hx
      exact mul_le_mul (ENNReal.ofReal_le_ofReal (hB (mem_image_of_mem ρ hx)))
        (hV x) zero_le zero_le
  have h₁ : I ρm ≤ I ρ + E * μ univ :=
    hCompare ρm ρ (fun L hL => (hm L hL).le)
  have h₂ : I ρ ≤ I ρm + E * μ univ :=
    hCompare ρ ρm (fun L hL => by rw [abs_sub_comm]; exact (hm L hL).le)
  have hIm : I ρm ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hIq,hErr⟩) h₁
  have hR₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hIq,hErr⟩) h₁
  have hR₂ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hIm,hErr⟩) h₂
  rw [ENNReal.toReal_add hIq hErr] at hR₁
  rw [ENNReal.toReal_add hIm hErr] at hR₂
  have hErrR : (E * μ univ).toReal = δ * C.toReal * (μ univ).toReal := by
    simp only [E, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le]
  change |(I ρm).toReal - (I ρ).toReal| ≤ δ * C.toReal * (μ univ).toReal
  rw [← hErrR, abs_le]
  exact ⟨by linarith, by linarith⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
