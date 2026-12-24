import Papers.WP.Proof.Geometry.LineConnectionSmooth

/-! Descent of the actual connection difference to the original smooth atlas. -/
noncomputable section
open scoped ContDiff Manifold Topology
namespace WP.Geometry.LineConnection
open ProjectiveNodal ProjectiveLineBundle ProjectiveDeRham FubiniStudy
open Bundle Set Filter ContinuousAlternatingMap

theorem pointPatch_transition (i j : Bool) (z : ℂ) (hz : z ∈ lineOverlap i j) :
    pointPatch i z = pointPatch j (lineTransition i j z) := by
  by_cases hij : i = j
  · subst j
    simp [lineTransition]
  · have hz' : z ≠ 0 := by simpa [lineOverlap,hij] using hz
    simp only [lineTransition,hij,↓reduceIte]
    exact pointPatch_change j i (Ne.symm hij) z hz'

set_option backward.isDefEq.respectTransparency false in
theorem pointPatch_derivative_transition (i j : Bool) (z : ℂ) (hz : z ∈ lineOverlap i j) :
    mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z =
      (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch j) (lineTransition i j z)).comp
        (fderiv ℝ (lineTransition i j) z) := by
  have he : pointPatch i =ᶠ[𝓝 z] pointPatch j ∘ lineTransition i j := by
    filter_upwards [(lineOverlap_isOpen i j).mem_nhds hz] with w hw
    exact pointPatch_transition i j w hw
  rw [he.mfderiv_eq]
  have h := mfderiv_comp z ((pointPatch_real_smooth j).mdifferentiableAt (by simp))
    ((lineTransition_smoothAt i j z hz).differentiableAt (by simp)).mdifferentiableAt
  change mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch j ∘ lineTransition i j) z = _
  simpa only [mfderiv_eq_fderiv] using h

theorem patch_chart_derivative_identity (i : Bool) (p : PLine)
    (hp : p ∈ (lineChart i).source) :
    (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) (lineChart i p)).comp
      (mvfderiv projectiveRealModel (lineChart i) p) = ContinuousLinearMap.id ℝ ℂ := by
  have he : pointPatch i ∘ (lineChart i) =ᶠ[𝓝 p] id := by
    filter_upwards [(lineChart i).open_source.mem_nhds hp] with q hq
    exact (lineChart i).left_inv hq
  have h := mfderiv_comp p ((pointPatch_real_smooth i).mdifferentiableAt (by simp))
    (lineChart_real_differentiable i p hp)
  rw [he.mfderiv_eq, mfderiv_id] at h
  exact h.symm

theorem differenceChartLinear_compatible (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E)
    (i j : Bool) (z : ℂ) (hz : z ∈ lineOverlap i j) :
    differenceChartLinear D E i z =
      (differenceChartLinear D E j (lineTransition i j z)).comp
        (fderiv ℝ (lineTransition i j) z) := by
  rw [differenceChartLinear_actual_pullback D E hD hE,
    differenceChartLinear_actual_pullback D E hD hE,
    pointPatch_derivative_transition i j z hz, pointPatch_transition i j z hz]
  rfl

def differenceChartForm (D E : Connection) (i : Bool) (z : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℂ) (0 : Fin 1)
    (differenceChartLinear D E i z)

theorem differenceChartForm_smooth (D E : Connection)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative E ∞] (i : Bool) :
    ContDiff ℝ ∞ (differenceChartForm D E i) :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℂ) (0 : Fin 1)).contDiff.comp
    (differenceChartLinear_smooth D E i)

/-- The actual smooth global one-form of the connection difference. -/
def differenceAtlas (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative E ∞] : atlasForms 1 :=
  ⟨fun i => ⟨differenceChartForm D E i,differenceChartForm_smooth D E i⟩, by
    intro i j z hz
    apply ContinuousAlternatingMap.ext
    intro v
    change differenceChartLinear D E i z (v 0) =
      differenceChartLinear D E j (lineTransition i j z)
        (fderiv ℝ (lineTransition i j) z (v 0))
    rw [differenceChartLinear_compatible D E hD hE i j z hz]
    rfl⟩

theorem differenceAtlas_actual_pullback (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative E ∞] (i : Bool) (z v : ℂ) :
    globalTensorPatchPullback (differenceAtlas D E hD hE) i z ![v] =
      scalarDifference D E (pointPatch i z)
        (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) z v) := by
  rw [globalTensorPatchPullback_eq]
  change differenceChartLinear D E i z v = _
  rw [differenceChartLinear_actual_pullback D E hD hE]
  rfl

theorem differenceAtlas_globalTensor (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative E ∞]
    (p : PLine) (v : TangentSpace projectiveRealModel p) :
    globalTensor (differenceAtlas D E hD hE) p ![v] = scalarDifference D E p v := by
  let i := preferredChart p
  have hp := preferredChart_mem p
  rw [globalTensor_eq_chart _ i p hp]
  change differenceChartLinear D E i (lineChart i p)
    (mvfderiv projectiveRealModel (lineChart i) p v) = _
  rw [differenceChartLinear_actual_pullback D E hD hE]
  have he : pointPatch i (lineChart i p) = p := (lineChart i).left_inv hp
  change scalarDifference D E (pointPatch i (lineChart i p))
    (mfderiv 𝓘(ℝ,ℂ) projectiveRealModel (pointPatch i) (lineChart i p)
      (mvfderiv projectiveRealModel (lineChart i) p v)) = _
  rw [he]
  have hv := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (patch_chart_derivative_identity i p hp)
  exact congrArg (scalarDifference D E p) hv

theorem differenceAtlas_section (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative E ∞]
    (s : ∀ p, HyperplaneFiber p) (p : PLine)
    (hs : MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
      (fun q => (⟨q,s q⟩ : HyperplaneTotal)) p) (v : TangentSpace projectiveRealModel p) :
    D s p v - E s p v = globalTensor (differenceAtlas D E hD hE) p ![v] • s p := by
  rw [differenceAtlas_globalTensor]
  exact scalarDifference_section D E hD hE s p hs v

/-- Uniqueness is stated using actual section values, not assigned coordinates. -/
theorem differenceAtlas_unique (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative E ∞]
    (β : atlasForms 1)
    (hβ : ∀ (s : ∀ p, HyperplaneFiber p) (p : PLine),
      MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
        (fun q => (⟨q,s q⟩ : HyperplaneTotal)) p →
      ∀ v : TangentSpace projectiveRealModel p,
        D s p v - E s p v = globalTensor β p ![v] • s p) :
    β = differenceAtlas D E hD hE := by
  apply globalTensor_injective 1
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  let i := preferredChart p
  have hp := preferredChart_mem p
  have hs := (globalFrame_smooth i).mdifferentiableAt (by simp) (x := p)
  have h := (hβ (globalFrame i) p hs (v 0)).symm.trans
    (differenceAtlas_section D E hD hE (globalFrame i) p hs (v 0))
  have hh := congrArg (hyperplaneFiberEquiv i p hp) h
  simp only [(hyperplaneFiberEquiv i p hp).map_smul, globalFrame_coordinate,
    smul_eq_mul, mul_one] at hh
  have hv : v = ![v 0] := by
    funext k
    fin_cases k
    rfl
  rw [hv]
  exact hh

/-- Precise existence-and-uniqueness theorem on the original actual bundle. -/
theorem exists_unique_actual_difference (D E : Connection)
    (hD : ComplexCompatible D) (hE : ComplexCompatible E)
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative E ∞] :
    ∃! α : atlasForms 1, ∀ (s : ∀ p, HyperplaneFiber p) (p : PLine),
      MDifferentiableAt projectiveRealModel (projectiveRealModel.prod 𝓘(ℝ,hyperplaneModel))
        (fun q => (⟨q,s q⟩ : HyperplaneTotal)) p →
      ∀ v : TangentSpace projectiveRealModel p,
        D s p v - E s p v = globalTensor α p ![v] • s p := by
  refine ⟨differenceAtlas D E hD hE, ?_, ?_⟩
  · intro s p hs v
    exact differenceAtlas_section D E hD hE s p hs v
  · intro β hβ
    exact differenceAtlas_unique D E hD hE β hβ

end WP.Geometry.LineConnection
