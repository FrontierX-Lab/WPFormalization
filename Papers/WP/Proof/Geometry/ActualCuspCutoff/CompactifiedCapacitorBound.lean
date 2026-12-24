import Papers.WP.Proof.Geometry.ActualCuspCutoff.CompactifiedCapacitorExact

/-! The quantitative zero-indexed variational upper bound from a compact
capacitor family. All mass and spectral values refer to the original surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.PlanarCutoffs

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Manifold ContDiff
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledGradient WP.V5.Spectral.FilledWeightCocycle WP.V5.Geometry.ConformalNormal
open WP.V5.Task2.CriticalMoving WP.V5.DenseSpectral

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance capBoundDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance capBoundFree : IsCancelSMul C.lift.group ℍ := C.free
local instance capBoundMeasurable : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance capBoundBorel : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

theorem original_variational_bound_of_conformal_capacitors
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
    (g j : ℕ) (c B : ℝ) (hc : 0 < c) (hB : 0 < B)
    (ha : 0 < (ActualPDE.surfaceArea C.lift.group univ).toReal)
    (F : Fin (j+1) → FilledPoint C.lift.group → ℂ)
    (hF : ∀ i, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (⊤ : ℕ∞) (F i))
    (hDis : Pairwise (fun i l => Disjoint (tsupport (F i)) (tsupport (F l))))
    (A : Fin (j+1) → Set (FilledPoint C.lift.group)) (hA : ∀ i, MeasurableSet (A i))
    (hOne : ∀ i, EqOn (F i) (fun _ => 1) (A i))
    (hMass : ∀ i, ENNReal.ofReal (c * (ActualPDE.surfaceArea C.lift.group univ).toReal /
      ((j:ℝ)+1)) ≤ originalFilledArea C (A i))
    (hEnergy : ∀ i, (∫⁻ p, ENNReal.ofReal (actualFilledDensity C (F i) p)
      ∂areaMeasure (actualWeight C)) ≤ ENNReal.ofReal (B*(1+((g:ℝ)+1)/((j:ℝ)+1)))) :
    originalClosedVariationalLevel C.lift.group hG j * ActualPDE.surfaceArea C.lift.group univ ≤
      ENNReal.ofReal (2*B/c*((g:ℝ)+(j:ℝ)+1)) := by
  let S := C.lift.group
  let v := (ActualPDE.surfaceArea S univ).toReal
  let k := (j:ℝ)+1
  let a := c*v/k
  let E := B*(1+((g:ℝ)+1)/k)
  have hk : 0 < k := by dsimp [k]; positivity
  have ha' : 0 < a := div_pos (mul_pos hc ha) hk
  have hE : 0 ≤ E := by
    dsimp [E]
    positivity
  obtain ⟨V,hV,hDim,hRayleigh⟩ := original_form_subspace_from_exact_filled_capacitors C
    hG (j+1) a E ha' hE F hF hDis A hA hOne hMass hEnergy
  have hvar := originalClosedVariationalLevel_le_of_subspace S hG j (E/a)
    (div_nonneg hE ha'.le) V hV hDim hRayleigh
  have hv : ActualPDE.surfaceArea S univ = ENNReal.ofReal v :=
    (ENNReal.ofReal_toReal ((ENNReal.toReal_pos_iff.mp ha).2.ne)).symm
  calc
    _ ≤ ENNReal.ofReal (E/a) * ActualPDE.surfaceArea S univ :=
      mul_le_mul_left hvar _
    _ = ENNReal.ofReal (B/c*((g:ℝ)+(j:ℝ)+2)) := by
      rw [hv, ← ENNReal.ofReal_mul (div_nonneg hE ha'.le)]
      congr 1
      dsimp [a,E,k]
      field_simp [hc.ne',ha.ne',hk.ne',show v ≠ 0 from ha.ne']
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hn : 0 ≤ (g:ℝ)+(j:ℝ) := by positivity
      have hcomp : (g:ℝ)+(j:ℝ)+2 ≤ 2*((g:ℝ)+(j:ℝ)+1) := by linarith
      calc
        _ ≤ (B/c) * (2*((g:ℝ)+(j:ℝ)+1)) :=
          mul_le_mul_of_nonneg_left hcomp (div_nonneg hB.le hc.le)
        _ = _ := by ring

end WP.V5.Spectral.PlanarCutoffs
