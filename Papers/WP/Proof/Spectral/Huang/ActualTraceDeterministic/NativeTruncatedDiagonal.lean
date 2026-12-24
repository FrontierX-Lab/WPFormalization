import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.NativeCuspConjugacy
import Papers.WP.Proof.Spectral.Huang.AmbientSource.GeometricTruncationArea

/-! Exact transport of the actual original geometric trace to the same
native half-plane fundamental domain and the same labelled cutoff. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel WP.V5.Stage1.CoherentLift
open WP.V5.Spectral WP.V5.Spectral.DetectorProof
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "S" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "SourceCusps" => ClassicalWPTypeSource.sourceCusps
  (ClassicalWPSource.typeData W g n hs) X

/-- The cutoff is transported as a pointwise equality of the exact
retained sets on the two presentations of the very same source. -/
theorem source_truncation_preimage_retained (Y : ℝ) :
    let C := SourceCusps
    let e := sourceIsometry S (hc g n X) C.lift
    e ⁻¹' (sourceCutoffSet A B W g n hs X Y) = retainedSourceCuspLocus C Y := by
  intro C e
  let := Representation.metricSpaceFromSpecification (B.group g n hs X) (B.geometry g n hs X)
  let := C.discrete
  let := C.free
  have hIdent (j : Fin n) (x y : ℝ) (hy : 0 < y) :
      B.pointIsometry g n hs X (e (OrbitSurface.projection C.lift.group
          (C.atlas.scaling (C.labels j) • Cusps.upperPoint x ⟨y,hy⟩))) =
        fullCuspPoint C j x y hy := by
    change B.pointIsometry g n hs X ((S).project
        (C.atlas.scaling (C.labels j) • Cusps.upperPoint x ⟨y,hy⟩)) = _
    rw [B.pointIsometry_projection]
    rfl
  ext p
  constructor
  · intro hp hU
    obtain ⟨i,_,⟨z,hz,rfl⟩,he⟩ := mem_iUnion.mp hU
    let j := C.labels.symm i
    have hi : C.labels j = i := C.labels.apply_symm_apply i
    have hPoint : Cusps.upperPoint z.re ⟨z.im,z.im_pos⟩ = z := by
      apply UpperHalfPlane.ext
      exact Complex.re_add_im (z : ℂ)
    apply hp j z.re z.im z.im_pos hz
    rw [← hIdent j z.re z.im z.im_pos,hi,hPoint,he]
  · intro hp
    change ∀ j : Fin n, ∀ x y : ℝ, ∀ hy : 0 < y, Y < y →
      B.pointIsometry g n hs X (e p) ≠ fullCuspPoint C j x y hy
    intro j x y hy hY he
    apply hp
    let z := Cusps.upperPoint x ⟨y,hy⟩
    let q := OrbitSurface.projection C.lift.group (C.atlas.scaling (C.labels j) • z)
    have hPq : p = q := e.injective ((B.pointIsometry g n hs X).injective
      (he.trans (hIdent j x y hy).symm))
    rw [hPq]
    refine mem_iUnion.mpr ⟨C.labels j,_,⟨z,?_,rfl⟩,rfl⟩
    change Y < z.im
    simpa only [z,Cusps.upperPoint,UpperHalfPlane.im,Complex.add_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_add,
      add_zero] using hY

/-- Integrate the actual source trace on the half-plane transversal
of the coherent lift used by the label atlas. The full exact signed
periodized kernel and normalized cusp cutoff are preserved. -/
theorem actual_trace_eq_native_fundamental_diagonal
    (b : HuangBump) (Q : ℕ) (p : Polynomial ℝ) (L : ℝ)
    (hY : 1 ≤ truncationHeight L Q) :
    let C := SourceCusps
    let Y := truncationHeight L Q
    let E := retainedSourceCuspLocus C Y
    let f := huangPolynomialTest b (Polynomial.X*p)
    let _ := C.discrete
    let _ := C.free
    geometricCutoffTrace A B W g n hs X b Q p L =
      ∫ z in OrbitSurface.fundamentalDomain C.lift.group,
        ∑' a : C.lift.group, E.indicator (fun _ => (1:ℝ))
          (OrbitSurface.projection C.lift.group z) * radialKernel f (dist z (a • z)) := by
  intro C Y E f
  let e := sourceIsometry S (hc g n X) C.lift
  let _ := C.discrete
  let _ := C.free
  let T := sourceCutoffSet A B W g n hs X Y
  let F := T.indicator (diagonalKernel S f)
  have hT : MeasurableSet T := (source_cutoff_area A B W g n hs X Y hY).1
  let D := OrbitSurface.fundamentalDomain C.lift.group
  have hD : MeasurableSet D := OrbitSurface.measurable_fundamentalDomain C.lift.group
  let π := OrbitSurface.projection C.lift.group
  let πD : D → OrbitSurface C.lift.group := π ∘ Subtype.val
  have hπ : Measurable π := OrbitSurface.measurable_projection C.lift.group
  have hπD : MeasurableEmbedding πD := by
    refine ⟨fun x y h => Subtype.ext
      (OrbitSurface.injOn_fundamentalDomain C.lift.group x.property y.property h),
      hπ.comp measurable_subtype_coe, ?_⟩
    rintro t ⟨U,hU,hu⟩
    have hImage : πD '' t = π '' (U ∩ D) := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        refine ⟨z.val,⟨?_,z.property⟩,rfl⟩
        rw [← hu] at hz
        exact hz
      · rintro ⟨z,⟨hz,hzD⟩,rfl⟩
        refine ⟨⟨z,hzD⟩,?_,rfl⟩
        rw [← hu]
        exact hz
    rw [hImage]
    exact (hU.inter hD).image_of_continuousOn_injOn
      (OrbitSurface.continuous_projection C.lift.group).continuousOn
      ((OrbitSurface.injOn_fundamentalDomain C.lift.group).mono inter_subset_right)
  have hMap : MeasurePreserving πD (Measure.comap Subtype.val (volume : Measure ℍ))
      (OrbitSurface.area C.lift.group) := by
    refine ⟨hπD.measurable,?_⟩
    change Measure.map (π ∘ Subtype.val) (Measure.comap Subtype.val (volume : Measure ℍ)) = _
    rw [← Measure.map_map hπ measurable_subtype_coe, map_comap_subtype_coe hD]
    exact (OrbitSurface.area_eq_map_restrict C.lift.group
      (OrbitSurface.isFundamentalDomain C.lift.group)).symm
  change (∫ z in T, diagonalKernel S f z ∂(S).area) = _
  rw [← integral_indicator hT]
  change (∫ z, F z ∂(S).area) = _
  have hE := sourceIsometry_area S (hc g n X) C.lift
  rw [← hE.integral_comp e.toHomeomorph.measurableEmbedding F]
  have hRead := hMap.integral_comp hπD (F ∘ e)
  refine hRead.symm.trans ?_
  change (∫ z : D, F (e (π z.1)) ∂Measure.comap Subtype.val volume) = _
  rw [integral_subtype_comap hD (fun z => F (e (π z)))]
  apply setIntegral_congr_fun hD
  intro z _
  dsimp only
  have hMem : e (π z) ∈ T ↔ π z ∈ E := by
    change π z ∈ e ⁻¹' T ↔ π z ∈ E
    rw [source_truncation_preimage_retained A B W g n hs X Y]
  change F (e (π z)) = _
  have hVal : diagonalKernel S f (e (π z)) = periodizedAbelKernel C.lift.group f z z :=
    diagonalKernel_eq_native_periodization S (hc g n X) C.lift f z
  unfold F
  by_cases h : π z ∈ E
  · rw [indicator_of_mem (hMem.mpr h), hVal, indicator_of_mem h]
    simp only [one_mul,periodizedAbelKernel,Subgroup.smul_def]
  · have h' : e (π z) ∉ T := fun hp => h (hMem.mp hp)
    rw [indicator_of_notMem h',indicator_of_notMem h]
    simp

end WP.V5.AmbientSpectral
