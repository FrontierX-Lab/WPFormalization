import Papers.WP.Proof.Geometry.ActualGenusZeroRootDepth
import Papers.WP.Proof.Geometry.ActualUnitCuspCanonicalProjection
import Papers.WP.Proof.Geometry.ActualModifiedArea.SourceStatistic
import Papers.WP.Proof.Geometry.NormalSourceCuspFilling.Compact
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! The projection and the conditional root depth in (Y.12) for a cusped WP sphere. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut

open Set MeasureTheory Metric
open scoped MatrixGroups UpperHalfPlane ENNReal
open WP WP.External WP.External.HyperbolicPacking
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.SourceCuspFilling
open WP.V5.Spectral.ModifiedArea

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "W₀" => actualCanonicalPositiveWPSource I₀ actual_joint_cohomological_comparison

set_option maxHeartbeats 3500000 in
-- The cusp labels, area and metric refer to the same SL lift of the measured quotient.
/-- The root has normalized area law conditional on the actual surface. -/
theorem actual_joint_sphere_root_depth (n : ℕ) (hn : 1 < n)
    (X : (G₀).Moduli 0 (n + 1) (fun _ => 0)) :
    let hs : WP.Stable 0 (n + 1) := by unfold WP.Stable; omega
    let C := ((W₀).typeData 0 (n + 1) hs).sourceCusps X
    letI := C.discrete
    letI := C.free
    let Γ := C.lift.group
    let μ := (OrbitSurface.area Γ univ)⁻¹ • OrbitSurface.area Γ
    ∃ (T : OrbitSurface Γ → OrbitSurface Γ) (P : ParabolicCuspClass Γ → SL(2,ℝ)),
      IsProbabilityMeasure μ ∧
      Measurable T ∧ IsUnitCuspProjector Γ T ∧ IsClosed (range T) ∧
      (∀ o : OrbitSurface Γ, ProperSpace ↥(range T ∪ {o})) ∧
      (∀ x, infDist x (range T) = dist x (T x)) ∧
      Measure.map T (OrbitSurface.area Γ) = (OrbitSurface.area Γ).restrict (range T) +
        Measure.sum (fun c => physicalHorocycleArclength Γ (P c) 1 1 (by norm_num)) ∧
      ∀ u : ℝ, 0 < u →
        μ {x | u < infDist x (range T)} =
          ENNReal.ofReal (((n : ℝ) + 1) * Real.exp (-u) / (2 * Real.pi * ((n : ℝ) - 1))) ∧
        μ {x | u < dist x (T x)} ≤ ENNReal.ofReal (Real.exp (-u)) := by
  have hs : WP.Stable 0 (n + 1) := by unfold WP.Stable; omega
  let C := ((W₀).typeData 0 (n + 1) hs).sourceCusps X
  let := C.discrete
  let := C.free
  let := sourceCuspFintype C
  let Γ := C.lift.group
  have hCusps : Fintype.card (ParabolicCuspClass Γ) = n + 1 :=
    (Fintype.card_congr (C.labels.trans (sourceCuspEquiv C))).symm.trans (Fintype.card_fin _)
  have hArea : OrbitSurface.area Γ univ = ENNReal.ofReal (2 * Real.pi * ((n : ℝ) - 1)) := by
    refine (source_lift_total_area W₀ hs X).trans ?_
    apply congrArg ENNReal.ofReal
    push_cast
    ring
  obtain ⟨g, P, T, hc, hf, hm, hv, hi, hr, hd, hMass, ht, hPush⟩ :=
    actual_complete_unit_cusp_framed_displacement_tail Γ
  have hT := actual_unit_cusp_projector_spec Γ g P T hc hf hv hi hr
  have hclosed : IsClosed (range T) := by
    obtain ⟨g', P', hc', hf', U, _, hv', hi', hr', hclosed', _⟩ :=
      actual_complete_unit_cusp_projection_area Γ
    have hU := actual_unit_cusp_projector_spec Γ g' P' U hc' hf' hv' hi' hr'
    rw [actual_unit_cusp_projector_unique Γ T U hT hU, hr']
    exact hclosed'
  have hN : 1 < (n : ℝ) := by exact_mod_cast hn
  have hPos : 0 < 2 * Real.pi * ((n : ℝ) - 1) := by positivity
  have hFin : OrbitSurface.area Γ univ ≠ ⊤ := by rw [hArea]; exact ENNReal.ofReal_ne_top
  have hNZ : OrbitSurface.area Γ univ ≠ 0 := by rw [hArea]; exact (ENNReal.ofReal_pos.mpr hPos).ne'
  refine ⟨T, P, ⟨?_⟩, hm, hT, hclosed, fun _ => ProperSpace.of_isClosed
    (hclosed.union isClosed_singleton), hd, hPush, ?_⟩
  · exact ENNReal.inv_mul_cancel hNZ hFin
  intro u hu
  constructor
  · simp_rw [hd]
    rw [ht u hu.le, hCusps, hArea, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_div_of_pos hPos, Nat.cast_add, Nat.cast_one]
  · have h := hMass 0 le_rfl
    rw [neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one] at h
    have hCap : (Fintype.card (ParabolicCuspClass Γ) : ℝ≥0∞) ≤ OrbitSurface.area Γ univ :=
      h.symm.le.trans (measure_mono (Set.subset_univ _))
    rw [ht u hu.le, div_eq_mul_inv, mul_comm, ← mul_assoc]
    apply le_trans (b := ((OrbitSurface.area Γ univ)⁻¹ * OrbitSurface.area Γ univ) *
      ENNReal.ofReal (Real.exp (-u)))
    · gcongr
    rw [ENNReal.inv_mul_cancel hNZ hFin, one_mul]

end WP.V5.GenuineChildCut
