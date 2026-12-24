import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.CuspCyclicDomain
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.ParabolicStripIntegral
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.SignedConjugacyUnfolding

/-! The signed contribution of a literal nonidentity parabolic conjugacy
class on the common original quotient truncation. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.AmbientSpectral

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.DetectorProof WP.V5.Spectral.ActualTraceDeterministic
open WP.V5.Spectral.UniformCusps
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

variable {Γ : Representation.SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- The actual retained portion of the surface in the same coherent cusp
lift. It removes precisely the labelled period-one tails at height Y. -/
def retainedSourceCuspLocus (Y : ℝ) : Set (OrbitSurface C.lift.group) :=
  (⋃ i : Fin C.atlas.count, OrbitSurface.projection C.lift.group ''
    ((fun z : ℍ => C.atlas.scaling i • z) '' {z : ℍ | Y < z.im}))ᶜ

theorem isOpen_compl_retainedSourceCuspLocus (Y : ℝ) :
    IsOpen (retainedSourceCuspLocus C Y)ᶜ := by
  rw [retainedSourceCuspLocus, compl_compl]
  apply isOpen_iUnion
  intro i
  exact (OrbitSurface.isOpenQuotientMap_projection C.lift.group).isOpenMap _
    ((Homeomorph.smul (C.atlas.scaling i) : ℍ ≃ₜ ℍ).isOpenMap _
      (isOpen_lt continuous_const UpperHalfPlane.continuous_im))

/-- A single geometric cusp translation contributes its signed scalar to
the actual trace. The original retained indicator is kept throughout the
conjugacy-class unfolding, and only removed from the full period by support. -/
theorem source_parabolic_power_conjugacy_integral (f : ℝ → ℝ) (hMeas : Measurable (deriv f))
    (T Y : ℝ) (hY : 0 < Y) (hScale : 2 * Real.sinh (T / 2) ≤ Y)
    (hSupp : ∀ u > T, f u = 0)
    (hAbs : IntegrableOn (fun r => radialKernel f r * Real.cosh (r / 2)) (Ioi 0) volume)
    (i : Fin C.atlas.count) (k : ℤ) (hk : k ≠ 0) :
    let E := retainedSourceCuspLocus C Y
    let γ := C.atlas.generator i
    let classTerm (z : ℍ) := ∑' d :
        {a : C.lift.group // ∃ g : C.lift.group, a = g*(γ^k)*g⁻¹},
      E.indicator (fun _ => (1:ℝ)) (OrbitSurface.projection C.lift.group z) *
        radialKernel f (dist z (d.val • z))
    IntegrableOn classTerm (OrbitSurface.fundamentalDomain C.lift.group) volume ∧
      (∫ z in OrbitSurface.fundamentalDomain C.lift.group, classTerm z) =
        ∫ y in Ioc 0 Y, radialKernel f (2*Real.arsinh (|(k:ℝ)|/(2*y)))/y^2 := by
  intro E γ classTerm
  let P := C.atlas.scaling i
  let S := {z : ℍ | z.re ∈ Ico 0 1}
  let J := {z : ℍ | z.im ≤ Y}
  let D := (fun z : ℍ => P • z) '' S
  let w := E.indicator (fun _ => (1:ℝ))
  let F (z : ℍ) := w (OrbitSurface.projection C.lift.group z) *
    radialKernel f (dist z ((γ^k : C.lift.group) • z))
  let V (y : ℝ) := radialKernel f (2*Real.arsinh (|(k:ℝ)|/(2*y)))
  have hF := generator_signed_frame C i
  have hγ : γ ∈ primitiveParabolics C.lift.group :=
    ⟨(generator_primitive C i).1,generator_abs_trace C i,(generator_primitive C i).2⟩
  have hE : MeasurableSet E := (isOpen_compl_retainedSourceCuspLocus C Y).measurableSet.of_compl
  have hw : Measurable w := measurable_const.indicator hE
  have hJ : MeasurableSet J := measurableSet_Iic.preimage UpperHalfPlane.continuous_im.measurable
  have hK : Measurable (radialKernel f) := measurable_radial_kernel f hMeas
  have hk₀ : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hHeight : Measurable (fun y : ℝ => |(k:ℝ)|/(2*y)) :=
    measurable_const.div (measurable_id.const_mul 2)
  have hV : Measurable V := hK.comp ((Real.continuous_arsinh.measurable.comp hHeight).const_mul 2)
  have hSupport (r : ℝ) (hr : T ≤ r) : radialKernel f r = 0 :=
    radialKernel_zero_outside f T hSupp hr
  have hi : IntegrableOn (fun y => V y/y^2) (Ioc 0 Y) volume :=
    (cusp_translation_integral (radialKernel f) hY (abs_pos.mpr hk₀) hAbs hSupport).1
  obtain ⟨hStripInt,hStrip⟩ := width_one_strip_height_integral V hV Y hi
  have hPoint : F ∘ (fun z : ℍ => P • z) = J.indicator (fun z : ℍ => V z.im) := by
    funext z
    have hDist : dist (P • z) ((γ^k : C.lift.group) • (P • z)) =
        2*Real.arsinh (|(k:ℝ)|/(2*z.im)) := by
      change dist (P • z) (((γ^k : C.lift.group):SL(2,ℝ)) • (P • z)) = _
      rw [Subgroup.coe_zpow,framed_parabolic_zpow P γ 1 hF,mul_one,
        (isometry_smul ℍ P).dist_eq,horizontal_displacement]
    change w (OrbitSurface.projection C.lift.group (P • z)) *
      radialKernel f (dist (P • z) ((γ^k : C.lift.group) • (P • z))) = _
    rw [hDist]
    have hLeft : w (OrbitSurface.projection C.lift.group (P • z)) * V z.im =
        E.indicator (fun _ => V z.im) (OrbitSurface.projection C.lift.group (P • z)) := by
      by_cases hp : OrbitSurface.projection C.lift.group (P • z) ∈ E
      · simp [w, indicator_of_mem hp]
      · simp [w, indicator_of_notMem hp]
    change w (OrbitSurface.projection C.lift.group (P • z)) * V z.im = _
    rw [hLeft]
    by_cases hz : z ∈ J
    · rw [indicator_of_mem hz]
      exact source_parabolic_kernel_full_strip C f T Y hY hScale hSupp i k hk z hz
    · rw [indicator_of_notMem hz]
      apply indicator_of_notMem
      have hz' : Y < z.im := lt_of_not_ge hz
      intro hRetained
      exact hRetained (mem_iUnion.mpr ⟨i, P • z, ⟨z,hz',rfl⟩,rfl⟩)
  have hIJ : J ∩ S = {z : ℍ | z.re ∈ Ico 0 1 ∧ z.im ≤ Y} := by
    ext z
    exact and_comm
  have hRestr : ((volume : Measure ℍ).restrict S).restrict J =
      volume.restrict {z : ℍ | z.re ∈ Ico 0 1 ∧ z.im ≤ Y} := by
    rw [Measure.restrict_restrict hJ,hIJ]
  have hEmb : MeasurableEmbedding (fun z : ℍ => P • z) := (Homeomorph.smul P).measurableEmbedding
  have hPres : MeasurePreserving (fun z : ℍ => P • z) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ P) volume
  have hPr : MeasurePreserving (fun z : ℍ => P • z)
      ((volume : Measure ℍ).restrict S) (volume.restrict D) := by
    refine ⟨hEmb.measurable,?_⟩
    have he := hEmb.restrict_map (volume : Measure ℍ) D
    rw [hPres.map_eq,show (fun z : ℍ => P • z) ⁻¹' D = S from
      preimage_image_eq _ hEmb.injective] at he
    exact he.symm
  have hFI : IntegrableOn F D volume := by
    apply (hPr.integrable_comp_emb hEmb).mp
    rw [hPoint,integrable_indicator_iff hJ]
    change Integrable _ (((volume : Measure ℍ).restrict S).restrict J)
    rw [hRestr]
    exact hStripInt
  have hCent : Subgroup.centralizer ({γ^k} : Set C.lift.group) = Subgroup.zpowers γ :=
    actual_unit_cusp_centralizer_power C.lift.group P γ hγ hF k hk
  have hD : IsFundamentalDomain (Subgroup.centralizer ({γ^k} : Set C.lift.group)) D volume :=
    hCent ▸ cusp_full_period_fundamentalDomain P γ hF
  obtain ⟨hClassInt,hClass⟩ := signed_deck_conjugacy_class_unfolding C.lift.group
    (γ^k) (radialKernel f) hK w hw D hD hFI
  refine ⟨hClassInt, hClass.trans ?_⟩
  change (∫ z in D, F z) = _
  rw [hPres.setIntegral_image_emb hEmb]
  change (∫ z in S, (F ∘ (fun u : ℍ => P • u)) z) = _
  rw [hPoint,integral_indicator hJ,hRestr]
  exact hStrip

end WP.V5.AmbientSpectral
