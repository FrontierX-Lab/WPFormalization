import Papers.WP.Proof.Geometry.ActualModifiedArea.RootDomination
import Papers.WP.Proof.Geometry.ActualCuspCutoff.TriangleAssembly

/-! Original hyperbolic support area of the reference-affine cutoff.
Only cusp disks meeting the selected physical faces contribute a
cusp error. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups BigOperators ENNReal

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.FilledCuspMeasure
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.FilledWeightArea WP.V5.Geometry.ConformalNormal

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance oldSupportDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance oldSupportFree : IsCancelSMul C.lift.group ℍ := C.free
local instance oldSupportMeasurable : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance oldSupportBorel : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- Only original cusp tails whose actual filled image intersects the
support occur, with their original cusp labels. -/
def oldSupportCusps (S : Set (FilledPoint C.lift.group)) : Finset (Fin C.atlas.count) :=
  Finset.univ.filter (fun j => ∃ p ∈ cuspRegion C.lift.group normInnerCut (C.atlas.generator j),
    oldPoint C.lift.group p ∈ S)

private theorem old_cusp_mass_fixed (j : Fin C.atlas.count) :
    OrbitSurface.area C.lift.group (cuspRegion C.lift.group normInnerCut (C.atlas.generator j)) =
      ENNReal.ofReal capCircumference := by
  unfold cuspRegion
  exact area_projected_parabolic_horoball C.lift.group (C.atlas.generator j)
    (generator_primitive C j).1 (generator_abs_trace C j) (generator_primitive C j).2
    normInnerCut normInnerCut_pos (normInnerCut_le_outer.trans (by norm_num))

/-- Exact support-local old-area comparison. The old core is dominated
pointwise in measure by the same smooth new area, and every contributing
cusp adds at most one old horocycle circumference. -/
theorem old_support_area_le_new_add_cusps (S : Set (FilledPoint C.lift.group)) (hS : MeasurableSet S) :
    oldFilledMeasure C S ≤ areaMeasure (actualWeight C) S +
      (oldSupportCusps C S).card * ENNReal.ofReal capCircumference := by
  let μ := OrbitSurface.area C.lift.group
  let K := uniformCore C normInnerCut normInnerCut_pos
  let U (j : Fin C.atlas.count) := cuspRegion C.lift.group normInnerCut (C.atlas.generator j)
  let s := oldPoint C.lift.group ⁻¹' S
  have hm := (continuous_oldPoint C.lift.group).measurable
  have hs : MeasurableSet s := hm hS
  have hK : MeasurableSet K := (uniform_core_closed C normInnerCut normInnerCut_pos).measurableSet
  have htotal : μ = μ.restrict K + ∑ j : Fin C.atlas.count, μ.restrict (U j) := by
    change _ = _ + ∑ j : Fin C.atlas.count, (OrbitSurface.area C.lift.group).restrict
        (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))
    rw [source_cusp_sum_measure C normInnerCut normInnerCut_pos
      (normInnerCut_le_outer.trans (by norm_num))]
    exact (Measure.restrict_add_restrict_compl hK).symm
  have hcore : (μ.restrict K) s ≤ areaMeasure (actualWeight C) S := by
    have hd : μ.restrict K ≤ modifiedOldMeasure C :=
      (core_measure_le_regularized C normInnerCut normInnerCut_pos).trans
        (original_cusp_measure_le_modified C)
    have h := Measure.map_mono hd hm S
    rw [Measure.map_apply hm hS] at h
    change _ ≤ filledModifiedMeasure C S at h
    rw [←actual_weight_area_eq_modified_measure C] at h
    exact h
  have htail (j : Fin C.atlas.count) :
      μ.restrict (U j) s ≤ if j ∈ oldSupportCusps C S then ENNReal.ofReal capCircumference else 0 := by
    by_cases hj : j ∈ oldSupportCusps C S
    · rw [ite_eq_left hj,Measure.restrict_apply hs,←old_cusp_mass_fixed C j]
      exact measure_mono inter_subset_right
    · rw [ite_eq_right hj,Measure.restrict_apply hs]
      have he : s ∩ U j = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,hp.2,hp.1⟩)
      rw [he,measure_empty]
  rw [oldFilledMeasure,Measure.map_apply hm hS]
  change μ s ≤ _
  have hEq := congrArg (fun ρ : Measure (OrbitSurface C.lift.group) => ρ s) htotal
  rw [Measure.add_apply,Measure.finsetSum_apply] at hEq
  rw [hEq]
  apply add_le_add hcore
  calc
    _ ≤ ∑ j : Fin C.atlas.count, if j ∈ oldSupportCusps C S then ENNReal.ofReal capCircumference else 0 :=
      Finset.sum_le_sum (fun j _ => htail j)
    _ = _ := by
      rw [←Finset.sum_filter]
      have hSelect : (Finset.univ.filter (fun j => j ∈ oldSupportCusps C S)) =
          oldSupportCusps C S := by ext j; simp
      rw [hSelect,Finset.sum_const,nsmul_eq_mul]

/-- Original hyperbolic support area is at most a fixed cost per allowed
physical face. The count is then bounded by the finite-network support
estimate, including all old cusp tails meeting those faces. -/
theorem old_support_area_le_face_count {I : Type*}
    (faces : Finset I) (cell : I → Set (FilledPoint C.lift.group))
    (S : Set (FilledPoint C.lift.group)) (hS : MeasurableSet S)
    (hsub : S ⊆ ⋃ i ∈ faces, cell i) (a : ℝ) (D : ℕ)
    (harea : ∀ i ∈ faces, areaMeasure (actualWeight C) (cell i) ≤ ENNReal.ofReal a)
    (hD : ∀ i ∈ faces, (oldSupportCusps C (cell i)).card ≤ D) :
    oldFilledMeasure C S ≤ faces.card * (ENNReal.ofReal a + D * ENNReal.ofReal capCircumference) := by
  have hOld : oldSupportCusps C S ⊆ faces.biUnion (fun i => oldSupportCusps C (cell i)) := by
    intro j hj
    obtain ⟨p,hp,hp'⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨i,hi,hpi⟩ := mem_iUnion₂.mp (hsub hp')
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,hp,hpi⟩⟩
  have hCount : (oldSupportCusps C S).card ≤ faces.card*D := by
    calc
      _ ≤ _ := Finset.card_le_card hOld
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ faces, D := Finset.sum_le_sum hD
      _ = _ := by simp [Finset.sum_const,mul_comm]
  have hNew : areaMeasure (actualWeight C) S ≤ faces.card*ENNReal.ofReal a := by
    calc
      _ ≤ areaMeasure (actualWeight C) (⋃ i ∈ faces, cell i) := measure_mono hsub
      _ ≤ ∑ i ∈ faces, areaMeasure (actualWeight C) (cell i) := measure_biUnion_finset_le faces cell
      _ ≤ ∑ _i ∈ faces, ENNReal.ofReal a := Finset.sum_le_sum harea
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  calc
    _ ≤ _ := old_support_area_le_new_add_cusps C S hS
    _ ≤ (faces.card : ℝ≥0∞)*ENNReal.ofReal a +
        (faces.card*D : ℝ≥0∞)*ENNReal.ofReal capCircumference :=
      add_le_add hNew (mul_le_mul' (by exact_mod_cast hCount) le_rfl)
    _ = _ := by ring

end WP.V5.Spectral.PlanarCutoffs
