import Papers.WP.Proof.Local.SurfaceRooting.CuspOccupation
import Papers.WP.Proof.Local.SurfaceRooting.SurfaceBorel
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.NativeCuspConjugacy

/-! The original normalized cusp cutoff is the actual short-parabolic event
at the moving point. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.AmbientSpectral

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.BallBorel WP.V5.Local.SurfaceRooting WP.V5.Local.TupleIntegral
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CyclicUnfold WP.V5.Local.CoreEndsDictionary
open WP.V5.Spectral.ActualTraceDeterministic WP.V5.Spectral.UniformCusps
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

/-- Representatives whose original deck has no parabolic displacement below
the width-one height threshold. The rooted test uses the actual conjugate
deck of a frame over the same upper-half-plane point. -/
def nativeRetainedEvent (Y : ℝ) : Set (SurfaceGroup × ℍ) :=
  {p | (reframedSurface p.1 (modelFrame (p.2, 0))).val ∉
    shortParabolicRootEvent (2 * Real.arsinh (1 / (2 * Y)))}

theorem measurableSet_nativeRetainedEvent (Y : ℝ) : MeasurableSet (nativeRetainedEvent Y) := by
  have hFrame : Measurable (fun p : SurfaceGroup × ℍ => modelFrame (p.2, 0)) :=
    continuous_modelFrame.measurable.comp (measurable_snd.prodMk measurable_const)
  have hState : Measurable (fun p : SurfaceGroup × ℍ =>
      (reframedSurface p.1 (modelFrame (p.2, 0))).val) :=
    measurable_subtype_coe.comp (measurable_reframedSurface.comp (measurable_fst.prodMk hFrame))
  exact (measurableSet_shortParabolicRootEvent _).compl.preimage hState

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

private theorem translated_cusp_power_displacement (i : Fin C.atlas.count)
    (d : C.lift.group) (k : ℤ) (w : ℍ) :
    let z := d • (C.atlas.scaling i • w)
    let a := d * (C.atlas.generator i)^k * d⁻¹
    dist z (a • z) = 2 * Real.arsinh (|(k : ℝ)| / (2 * w.im)) := by
  intro z a
  let P := C.atlas.scaling i
  let g := C.atlas.generator i
  change dist ((d : SL(2, ℝ)) • (P • w))
    (((d * g^k * d⁻¹ : C.lift.group) : SL(2, ℝ)) • ((d : SL(2, ℝ)) • (P • w))) = _
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul,
    mul_smul, (isometry_smul ℍ (d : SL(2, ℝ))).dist_eq]
  rw [Subgroup.coe_zpow, framed_parabolic_zpow P g 1 (generator_signed_frame C i), mul_one,
    (isometry_smul ℍ P).dist_eq, horizontal_displacement]

set_option maxHeartbeats 1600000 in
-- The exact displacement test uses the original conjugation and cusp labels.
/-- The exact label-indexed original geometric cutoff is the Borel test on
the same actual PSL surface and the same lifted point. -/
theorem retainedSourceCuspLocus_iff_nativeRetainedEvent
    (Y : ℝ) (hY : 0 < Y) (z : ℍ) :
    OrbitSurface.projection C.lift.group z ∈ retainedSourceCuspLocus C Y ↔
      (Γ, z) ∈ nativeRetainedEvent Y := by
  let R := 2 * Real.arsinh (1 / (2 * Y))
  have hre := reframe_cusp_event_iff_lift_at Γ C.lift (modelFrame (z, 0)) z
    (modelFrame_smul_I (z, 0)) R
  have hShort : (∃ a : C.lift.group, a ≠ 1 ∧ |Matrix.trace (a : SL(2, ℝ)).val| = 2 ∧
      dist z (a • z) < R) ↔ OrbitSurface.projection C.lift.group z ∈
        ⋃ i : Fin C.atlas.count, OrbitSurface.projection C.lift.group ''
          ((fun w : ℍ => C.atlas.scaling i • w) '' {w : ℍ | Y < w.im}) := by
    constructor
    · rintro ⟨a, ha, haTrace, haLt⟩
      obtain ⟨j, d, k, hk, he⟩ := (C.peripheral.complete (C.lift.equivalence a)).mp
        ((lift_parabolic_iff Γ C.lift a ha).mpr haTrace)
      let i := C.labels j
      let b := C.lift.equivalence.symm d
      have he' : a = b * (C.atlas.generator i)^k * b⁻¹ := by
        apply C.lift.equivalence.injective
        have hLabel : C.lift.equivalence (C.atlas.generator i) = C.peripheral.generator j :=
          Subtype.ext (C.generator_eq j).symm
        rw [map_mul, map_mul, map_inv, map_zpow, hLabel, C.lift.equivalence.apply_symm_apply]
        exact he
      let P := C.atlas.scaling i
      let w : ℍ := P⁻¹ • ((b : SL(2, ℝ))⁻¹ • z)
      have hz : b • (P • w) = z := by
        change (b : SL(2, ℝ)) • (P • (P⁻¹ • ((b : SL(2, ℝ))⁻¹ • z))) = z
        rw [smul_inv_smul, smul_inv_smul]
      have hDist := translated_cusp_power_displacement C i b k w
      dsimp only at hDist
      rw [hz, ← he'] at hDist
      rw [hDist] at haLt
      have hs : |(k : ℝ)| / (2 * w.im) < 1 / (2 * Y) :=
        Real.arsinh_lt_arsinh.mp (by dsimp [R] at haLt; linarith only [haLt])
      have hk' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      have hh := (div_lt_div_iff₀ (by positivity : 0 < 2 * w.im)
        (by positivity : 0 < 2 * Y)).mp hs
      have hw : Y < w.im := by nlinarith only [hh, mul_le_mul_of_nonneg_right hk' hY.le]
      refine mem_iUnion.mpr ⟨i, P • w, ⟨w, hw, rfl⟩, ?_⟩
      exact (OrbitSurface.projection_eq_iff C.lift.group _ _).mpr ⟨b,hz⟩
    · intro h
      obtain ⟨i, _, ⟨w, hw, rfl⟩, he⟩ := mem_iUnion.mp h
      obtain ⟨b, hb⟩ := (OrbitSurface.projection_eq_iff C.lift.group _ _).mp he
      let a := b * C.atlas.generator i * b⁻¹
      have ha : a ≠ 1 := by
        let e := MulAut.conj b
        simpa only [a, e, MulAut.conj_apply, map_one] using
          e.injective.ne (generator_primitive C i).1
      have haTrace : |Matrix.trace (a : SL(2, ℝ)).val| = 2 := by
        simp only [a, Subgroup.coe_mul, Subgroup.coe_inv,
          WP.Geometry.HyperbolicModel.Axial.trace_conjugate]
        exact generator_abs_trace C i
      have ht := translated_cusp_power_displacement C i b 1 w
      dsimp only at ht
      rw [hb, zpow_one, Int.cast_one, abs_one] at ht
      refine ⟨a, ha, haTrace, ?_⟩
      rw [ht]
      change 2 * Real.arsinh (1 / (2 * w.im)) < 2 * Real.arsinh (1 / (2 * Y))
      exact mul_lt_mul_of_pos_left
        (Real.arsinh_lt_arsinh.mpr (one_div_lt_one_div_of_lt (by positivity)
          (mul_lt_mul_of_pos_left hw (by norm_num)))) (by norm_num)
  exact not_congr (hShort.symm.trans hre.symm)

end WP.V5.AmbientSpectral
