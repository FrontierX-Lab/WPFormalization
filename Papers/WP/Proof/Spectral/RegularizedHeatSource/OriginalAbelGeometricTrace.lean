import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.ActualGeometricTrace
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalLabelledCuspGeometry
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CuspFrameIncidence
import Papers.WP.Proof.Geometry.ActualWideCuspOccupation

/-! The exact finite-cut geometric trace of every original compact Abel
test on its literal retained quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Set MeasureTheory Function
open scoped MatrixGroups UpperHalfPlane ENNReal ContDiff

namespace WP.V5.Stage1.RegularizedHeat

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.ActualTraceDeterministic
open WP.V5.AmbientSpectral WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.RegularizedHeat.CuspAtlasCount WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open WP.Geometry.ActualOrientedPrimitive WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local notation "D" => C.lift.group
local notation "π" => OrbitSurface.projection D
local notation "μ" => OrbitSurface.area D

/-- The literal retained area subtracts the width-one area (1/Y) of each
original cusp, using the same atlas chart as the geometric trace. -/
theorem original_labelled_retained_area
    (hFin : μ univ≠⊤) (Y : ℝ) (hY : 1≤Y) (hAtlas : ∀ i, C.atlas.height i≤Y) :
    Measure.real μ (retainedSourceCuspLocus C Y) = Measure.real μ univ-(n:ℝ)/Y := by
  let _ : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hFin⟩
  let V (i : Fin C.atlas.count) :=
    π '' ((fun z : ℍ => C.atlas.scaling i • z) '' {z : ℍ | Y<z.im})
  have hOpen (i : Fin C.atlas.count) : IsOpen (V i) :=
    (OrbitSurface.isOpenQuotientMap_projection D).isOpenMap _
      ((Homeomorph.smul (C.atlas.scaling i) : ℍ ≃ₜ ℍ).isOpenMap _
        (isOpen_lt continuous_const UpperHalfPlane.continuous_im))
  have hVD : Pairwise (Disjoint on V) := by
    intro i j hij
    apply (C.atlas.disjoint i j hij).mono <;>
      rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    · exact actual_cusp_point_mem_atlas_tail_of_height D C.atlas i z ((hAtlas i).trans_lt hz)
    · exact actual_cusp_point_mem_atlas_tail_of_height D C.atlas j z ((hAtlas j).trans_lt hz)
  have hY0 : 0<Y := zero_lt_one.trans_le hY
  let e := Real.arsinh (1/(2*Y))
  have he : 0<e := Real.arsinh_pos_iff.mpr (one_div_pos.mpr (mul_pos (by norm_num) hY0))
  have hE : |(1:ℝ)|/(2*Real.sinh e)=Y := by
    dsimp [e]
    rw [abs_one,Real.sinh_arsinh]
    field_simp
  have hArea (i : Fin C.atlas.count) : Measure.real μ (V i)=1/Y := by
    let a : primitiveParabolics D := ⟨C.atlas.generator i,generator_primitive D C.atlas i⟩
    have hf := generator_inFrame D C.atlas i
    have hEq := projection_image_cuspPeriodStrip D a.val (C.atlas.scaling i) 1 e one_ne_zero he hf
    rw [displacementRegion_horoball (C.atlas.scaling i) a.val 1 e he hf] at hEq
    unfold cuspPeriodStrip horoball at hEq
    rw [hE,abs_one] at hEq
    change (π '' ((fun z : ℍ => C.atlas.scaling i • z) '' horoballStrip 1 Y))=V i at hEq
    have hb : 0<1/Y := one_div_pos.mpr hY0
    have hb2 : 1/Y≤2 := (div_le_iff₀ hY0).mpr (by linarith)
    have hMass := actual_standard_cusp_tail_area D (C.atlas.scaling i) a hf (1/Y) hb hb2
    rw [one_div_div,div_one,hEq] at hMass
    rw [measureReal_def,hMass,ENNReal.toReal_ofReal hb.le]
  change Measure.real μ (⋃ i, V i)ᶜ=_
  rw [measureReal_compl (MeasurableSet.iUnion fun i => (hOpen i).measurableSet),
    measureReal_iUnion_fintype hVD (fun i => (hOpen i).measurableSet)]
  have hcard : n=C.atlas.count := by simpa using Fintype.card_congr C.labels
  simp only [hArea,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hCast : (C.atlas.count : ℝ) = n := by exact_mod_cast hcard.symm
  rw [hCast]
  ring

/-- The original compact Abel diagonal on the retained quotient is
exactly the physical identity, parabolic, and primitive hyperbolic sum. -/
theorem original_compact_abel_geometric_trace
    (hFin : μ univ≠⊤) (f : ℝ→ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hComp : HasCompactSupport f)
    (T Y : ℝ) (hT : 0≤T) (hY₁ : 1≤Y) (hAtlas : ∀ i, C.atlas.height i≤Y)
    (hExp : Real.exp (T/2)≤Y) (hScale : 2*Real.sinh (T/2)≤Y)
    (hSupp : ∀ u>T, f u=0) :
    let E := retainedSourceCuspLocus C Y
    let F := OrbitSurface.fundamentalDomain D
    (∫ z in F, ∑' a : D, E.indicator (fun _ => (1:ℝ)) (π z) *
      radialKernel f (dist z (a • z))) =
    (Measure.real μ univ-(n:ℝ)/Y)*radialKernel f 0+
      (n:ℝ)*(2*∫ r in Icc 0 T, radialKernel f r*Real.cosh (r/2)*
        ∑ k ∈ Finset.Icc 1 ⌊2*Y*Real.sinh (r/2)⌋₊, (k:ℝ)⁻¹)+
      ∑' p : Classes.Primitive D×ℕ, Classes.length D p.1 /
        Real.sinh ((((p.2:ℝ)+1)*Classes.length D p.1)/2) *
          f (((p.2:ℝ)+1)*Classes.length D p.1) := by
  intro E F
  let W (z : ℍ) := E.indicator (fun _ => (1:ℝ)) (π z)
  let I (z : ℍ) := W z*radialKernel f 0
  let P (z : ℍ) := ∑' d : {a : D | IsParabolicPSL (C.lift.equivalence a : PSL2)},
    W z*radialKernel f (dist z (d.val • z))
  let H (z : ℍ) := ∑' d : {a : D | 2 < abs (Matrix.trace (a : SL(2,ℝ)).val)},
    W z*radialKernel f (dist z (d.val • z))
  have hE : MeasurableSet E := (isOpen_compl_retainedSourceCuspLocus C Y).measurableSet.of_compl
  have hF := OrbitSurface.measurable_fundamentalDomain D
  have hπ := OrbitSurface.measurable_projection D
  let ν := (volume : Measure ℍ).restrict F
  have hMap : Measure.map π ν=μ :=
    (OrbitSurface.area_eq_map_restrict D (OrbitSurface.isFundamentalDomain D)).symm
  have hν : ν (π ⁻¹' E)=μ E := by rw [←Measure.map_apply hπ hE,hMap]
  have hEq : I=(π ⁻¹' E).indicator (fun _ => radialKernel f 0) := by
    funext z
    by_cases hz : π z∈E <;> simp [I,W,hz]
  have hI : Integrable I ν := by
    rw [hEq,integrable_indicator_iff (hπ hE)]
    exact integrableOn_const (ne_top_of_le_ne_top hFin (by rw [hν]; exact measure_mono (subset_univ _)))
  have hReadI : (∫ z,I z ∂ν)=(Measure.real μ univ-(n:ℝ)/Y)*radialKernel f 0 := by
    rw [hEq,integral_indicator (hπ hE),setIntegral_const,smul_eq_mul,measureReal_def,hν,
      ←measureReal_def,original_labelled_retained_area C hFin Y hY₁ hAtlas]
  have hDeriv := hSmooth.continuous_deriv (by simp)
  have hdI : Integrable (deriv f) (volume : Measure ℝ) :=
    hDeriv.integrable_of_hasCompactSupport hComp.deriv
  have hAbs := (abel_weighted_absolute_integral (deriv f) hDeriv.measurable hdI.integrableOn).1
  obtain ⟨hP,hReadP⟩ := source_parabolic_trace_harmonic C f hDeriv.measurable T Y hT
    (zero_lt_one.trans_le hY₁) hScale hSupp hAbs
  obtain ⟨hH,hReadH⟩ := source_hyperbolic_trace_unoriented C hFin f hSmooth hComp T Y hT hExp hSupp
  change Integrable P ν at hP
  change Integrable H ν at hH
  change (∫ z in F, P z) = _ at hReadP
  change (∫ z in F, H z) = _ at hReadH
  calc
    _ = ∫ z in F, I z+P z+H z :=
      setIntegral_congr_fun hF (fun z _ => native_deck_sum_partition C f T Y hSupp z)
    _ = (∫ z,I z ∂ν)+(∫ z in F,P z)+(∫ z in F,H z) := by
      calc
        _ = (∫ z, I z + P z ∂ν) + (∫ z in F, H z) := integral_add (hI.add hP) hH
        _ = _ := congrArg (fun a : ℝ => a + (∫ z in F, H z)) (integral_add hI hP)
    _ = _ := by rw [hReadI,hReadP,hReadH]

end WP.V5.Stage1.RegularizedHeat
