import Papers.WP.Proof.Geometry.ProjectiveMarkedCotangent
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
namespace WP.Geometry.ProjectiveNodal
open Matrix OnePoint Set Topology
open OnePointMobiusTopology WP.Geometry.KernelCoordinateProbe
open scoped Manifold ContDiff

def normScalarFormula : Fin 3 → Fin 4 → (ℂ × ℂ) → ℂ :=
  ![![fun z => z.2, fun z => z.1*z.2, fun z => z.1, fun z => z.1],
    ![fun z => z.2/(z.2-1), fun z => 1-z.1, fun z => 1-z.1*z.2, fun z => 1-z.1],
    ![fun z => z.1*z.2, fun z => z.2, fun z => z.1⁻¹, fun z => z.1⁻¹]]

def markedProjectionCoefficient : Fin 3 → Fin 4 → ℂ → ℂ :=
  ![![fun _ => 1, fun u => u, fun _ => 1, fun u => -u],
    ![fun _ => -1, fun _ => -1, fun u => -u, fun u => u],
    ![fun u => u, fun _ => 1, fun _ => -1, fun u => u⁻¹]]

theorem finiteValue_reciprocal_reflect_reciprocal (z : ℂ) :
    finiteValue (reciprocal (reflectLine (reciprocal (z : PLine)))) = z/(z-1) := by
  by_cases hz : z = 1
  · subst z
    simp [reciprocal_coe,finiteValue]
  · have h := congrArg (fun p : PLine => finiteValue (reciprocal p))
      (reflectLine_inverse_chart z hz)
    simpa [pointPatch] using h

/-- All twelve formulas, including totalized inverse values at zero and poles. -/
theorem normScalarFormula_actual (i : Fin 3) (a : Fin 4) (z : ℂ × ℂ) :
    lineCoordinates (if a = 0 then true else false)
      (boundaryPointHomeomorph i
        (firstProjective (parametrization (markChartIndex (boundaryRelabel i a)) z))) =
      normScalarFormula i a z := by
  fin_cases i <;> fin_cases a <;>
    simp [boundaryPointHomeomorph,boundaryRelabel,Equiv.swap_apply_def,markChartIndex,
      firstProjective,parametrization,lineCoordinates,normScalarFormula,
      finiteValue_reciprocal_reflect_reciprocal]
  · change finiteValue (reciprocal (reciprocal ((z.1*z.2 : ℂ) : PLine))) = z.1*z.2
    simp
  · change finiteValue (reciprocal (reciprocal (z.2 : PLine))) = z.2
    simp
  · change finiteValue (reciprocal (z.1 : PLine)) = z.1⁻¹
    simp
  · change finiteValue (reciprocal (z.1 : PLine)) = z.1⁻¹
    simp


def normScalarDifferential : Fin 3 → Fin 4 → ℂ → ((ℂ × ℂ) →L[ℂ] ℂ) :=
  ![![fun _ => ContinuousLinearMap.snd ℂ ℂ ℂ,
      fun u => u • ContinuousLinearMap.snd ℂ ℂ ℂ,
      fun _ => ContinuousLinearMap.fst ℂ ℂ ℂ,
      fun _ => ContinuousLinearMap.fst ℂ ℂ ℂ],
    ![fun _ => -ContinuousLinearMap.snd ℂ ℂ ℂ,
      fun _ => -ContinuousLinearMap.fst ℂ ℂ ℂ,
      fun u => (-u) • ContinuousLinearMap.snd ℂ ℂ ℂ,
      fun _ => -ContinuousLinearMap.fst ℂ ℂ ℂ],
    ![fun u => u • ContinuousLinearMap.snd ℂ ℂ ℂ,
      fun _ => ContinuousLinearMap.snd ℂ ℂ ℂ,
      fun _ => -ContinuousLinearMap.fst ℂ ℂ ℂ,
      fun u => (-(u^2)⁻¹) • ContinuousLinearMap.fst ℂ ℂ ℂ]]

theorem normScalarFormula_hasFDerivAt_mark (i : Fin 3) (a : Fin 4) (u : ℂ) (hu : u ≠ 0) :
    HasFDerivAt (normScalarFormula i a) (normScalarDifferential i a u)
      (markChartCoordinates (boundaryRelabel i a) u) := by
  fin_cases i <;> fin_cases a
  · exact hasFDerivAt_snd
  · change HasFDerivAt (fun z : ℂ × ℂ => z.1*z.2)
      (u • ContinuousLinearMap.snd ℂ ℂ ℂ) (u,0)
    convert (hasFDerivAt_fst (𝕜 := ℂ) (p := (u,(0:ℂ)))).mul hasFDerivAt_snd using 1
    apply ContinuousLinearMap.ext
    intro v
    simp
  · exact hasFDerivAt_fst
  · exact hasFDerivAt_fst
  · change HasFDerivAt (fun z : ℂ × ℂ => z.2/(z.2-1))
      (-ContinuousLinearMap.snd ℂ ℂ ℂ) (u,0)
    have h : HasDerivAt (fun z : ℂ => z/(z-1)) (-1) 0 := by
      convert (hasDerivAt_id (0:ℂ)).fun_div ((hasDerivAt_id (0:ℂ)).sub_const 1)
        (by norm_num) using 1 <;> norm_num
    convert h.comp_hasFDerivAt (u,(0:ℂ)) (hasFDerivAt_snd (𝕜 := ℂ)) using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro v
      simp
  · exact (hasFDerivAt_fst (𝕜 := ℂ)).const_sub 1
  · change HasFDerivAt (fun z : ℂ × ℂ => 1-z.1*z.2)
      ((-u) • ContinuousLinearMap.snd ℂ ℂ ℂ) (u,0)
    convert ((hasFDerivAt_fst (𝕜 := ℂ) (p := (u,(0:ℂ)))).mul
      hasFDerivAt_snd).const_sub 1 using 1
    apply ContinuousLinearMap.ext
    intro v
    simp
  · exact (hasFDerivAt_fst (𝕜 := ℂ)).const_sub 1
  · change HasFDerivAt (fun z : ℂ × ℂ => z.1*z.2)
      (u • ContinuousLinearMap.snd ℂ ℂ ℂ) (u,0)
    convert (hasFDerivAt_fst (𝕜 := ℂ) (p := (u,(0:ℂ)))).mul hasFDerivAt_snd using 1
    apply ContinuousLinearMap.ext
    intro v
    simp
  · exact hasFDerivAt_snd
  · change HasFDerivAt (fun z : ℂ × ℂ => z.1⁻¹)
      (-ContinuousLinearMap.fst ℂ ℂ ℂ) (1,u)
    convert (hasDerivAt_inv (x := (1:ℂ)) one_ne_zero).comp_hasFDerivAt
      ((1:ℂ),u) (hasFDerivAt_fst (𝕜 := ℂ)) using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro v
      simp
  · exact (hasDerivAt_inv hu).comp_hasFDerivAt (u,(1:ℂ)) (hasFDerivAt_fst (𝕜 := ℂ))

theorem normScalarFormula_differentiableAt_mark (i : Fin 3) (a : Fin 4) (u : ℂ) (hu : u ≠ 0) :
    DifferentiableAt ℂ (normScalarFormula i a) (markChartCoordinates (boundaryRelabel i a) u) :=
  (normScalarFormula_hasFDerivAt_mark i a u hu).differentiableAt

theorem normScalarFormula_fderiv_mark (i : Fin 3) (a : Fin 4) (u : ℂ) (hu : u ≠ 0) :
    fderiv ℂ (normScalarFormula i a) (markChartCoordinates (boundaryRelabel i a) u) =
      normScalarDifferential i a u := (normScalarFormula_hasFDerivAt_mark i a u hu).fderiv

theorem normScalarFormula_vertical_derivative (i : Fin 3) (a : Fin 4) (u : ℂ) (hu : u ≠ 0) :
    fderiv ℂ (normScalarFormula i a) (markChartCoordinates (boundaryRelabel i a) u)
      (markedModelFrame (boundaryRelabel i a) u 1) = markedProjectionCoefficient i a u := by
  rw [normScalarFormula_fderiv_mark i a u hu]
  fin_cases i <;> fin_cases a <;>
    simp [normScalarDifferential,markedModelFrame,boundaryRelabel,Equiv.swap_apply_def,
      markedProjectionCoefficient]
  field_simp

theorem markedProjectionCoefficient_ne_zero (i : Fin 3) (a : Fin 4) (u : ℂ) (hu : u ≠ 0) :
    markedProjectionCoefficient i a u ≠ 0 := by
  fin_cases i <;> fin_cases a <;> simp [markedProjectionCoefficient,hu]

end WP.Geometry.ProjectiveNodal
