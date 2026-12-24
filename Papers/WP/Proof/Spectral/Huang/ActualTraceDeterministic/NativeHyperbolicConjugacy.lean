import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.NativeCuspConjugacy
import Papers.WP.Proof.Spectral.Huang.AmbientSource.ActualHyperbolicOrbitalRow
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots

/-! The hyperbolic class is unfolded on the original common truncation.
Its signed integral equals the full bilateral Fermi orbital row. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.AmbientSpectral

open WP.V5.Local WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open Axial Axial.Classification Axial.AxisClassification Axial.PrimitiveRoots
open Axial.Uniqueness Axial.CyclicCoordinates
open WP.V5.Spectral.DetectorProof WP.V5.Spectral.ActualTraceDeterministic
open WP.V5.Spectral.UniformCusps
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

variable {Γ : Representation.SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

private theorem trace_two_of_source_cusp_power (i : Fin C.atlas.count) (k : ℤ) :
    |Matrix.trace (((C.atlas.generator i)^k : C.lift.group):SL(2,ℝ)).val| = 2 := by
  let P := C.atlas.scaling i
  let a := C.atlas.generator i
  let b := ((a^k:C.lift.group):SL(2,ℝ))
  have hb : inFrame P b = unipotent ((k:ℝ)*1) ∨ inFrame P b = -unipotent ((k:ℝ)*1) := by
    change inFrame P ((a^k : C.lift.group):SL(2,ℝ)) = _ ∨ _
    rw [Subgroup.coe_zpow]
    exact signed_inFrame_zpow_in_cusp_frame P a 1 (by norm_num) (generator_signed_frame C i) k
  have hTrace : Matrix.trace (inFrame P b).val = Matrix.trace b.val := trace_inFrame P b
  rw [← hTrace]
  exact signed_unipotent_abs_trace _ _ hb

/-- The original hyperbolic kernel vanishes on every removed lift at the
common cutoff, before any conjugacy class or integral is introduced. -/
theorem source_hyperbolic_kernel_zero_on_removed
    (f : ℝ → ℝ) (T Y : ℝ) (hY : Real.exp (T / 2) ≤ Y) (hSupp : ∀ u > T, f u = 0)
    (a : C.lift.group) (ha : 2 < |Matrix.trace (a : SL(2, ℝ)).val|) (z : ℍ)
    (hz : OrbitSurface.projection C.lift.group z ∉ retainedSourceCuspLocus C Y) :
    radialKernel f (dist z (a • z)) = 0 := by
  have hU : OrbitSurface.projection C.lift.group z ∈
      ⋃ j : Fin C.atlas.count, OrbitSurface.projection C.lift.group ''
        ((fun w : ℍ => C.atlas.scaling j • w) '' {w : ℍ | Y < w.im}) := by
    by_contra h
    exact hz h
  obtain ⟨i,_,⟨w,hw,rfl⟩,he⟩ := mem_iUnion.mp hU
  let P := C.atlas.scaling i
  let γ := C.atlas.generator i
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff C.lift.group _ _).mp he
  change g • (P • w) = z at hg
  let b := g⁻¹*a*g
  have hTrace : Matrix.trace (b:SL(2,ℝ)).val = Matrix.trace (a:SL(2,ℝ)).val := by
    simpa only [b, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using
      trace_conjugate a (g:SL(2,ℝ))⁻¹
  have hb : b ∉ Subgroup.zpowers γ := by
    rintro ⟨k,hk⟩
    have h := trace_two_of_source_cusp_power C i k
    change (γ^k:C.lift.group) = b at hk
    rw [hk,hTrace] at h
    exact ha.ne' h
  have hγ : γ ∈ primitiveParabolics C.lift.group :=
    ⟨(generator_primitive C i).1,generator_abs_trace C i,(generator_primitive C i).2⟩
  have hD₀ := actual_unit_cusp_noncusp_displacement C.lift.group P γ b hγ
    (generator_signed_frame C i) hb w
  have hD : dist (P • w) ((b:SL(2,ℝ)) • (P • w)) = dist z (a • z) := by
    have hIso : Isometry (fun x : ℍ => g • x) := isometry_smul ℍ (g:SL(2,ℝ))
    have hgb : g*b = a*g := by unfold b; group
    change dist (P • w) (b • (P • w)) = _
    rw [← hIso.dist_eq,← mul_smul,hgb,mul_smul,hg]
  have hlog : T/2 < Real.log w.im := (Real.lt_log_iff_exp_lt w.im_pos).mpr
    (hY.trans_lt hw)
  apply radialKernel_zero_outside f T hSupp
  rw [← hD]
  linarith only [hD₀,hlog]

private theorem trace_hyperbolic_positive_power (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (k : ℕ) (hk : 0 < k) :
    2 < |Matrix.trace (A^k).val| :=
  hyperbolic_of_positive_axis (A^k) (hyperbolicAxis A hA) (isometry_hyperbolicAxis A hA)
    ((k:ℝ)*translationLength A)
    (mul_pos (Nat.cast_pos.mpr hk) (translationLength_pos A hA))
    (pow_smul_axis A (hyperbolicAxis A hA) (translationLength A)
      (hyperbolicAxis_translates A hA) k)

/-- The original hyperbolic orbital term for one positive repetition of
an actual primitive. The opposite orientation is accounted for by its
own inverse primitive. -/
theorem source_hyperbolic_power_conjugacy_integral
    (f : ℝ → ℝ) (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hComp : HasCompactSupport f)
    (T Y : ℝ) (hY : Real.exp (T / 2) ≤ Y) (hSupp : ∀ u > T, f u = 0)
    (a : C.lift.group) (ha : 2 < |Matrix.trace (a : SL(2, ℝ)).val|)
    (hPrim : ∀ g : C.lift.group, ∀ m : ℕ, 2 ≤ m → g^m ≠ a) (k : ℕ) (hk : 0 < k) :
    let E := retainedSourceCuspLocus C Y
    let classTerm (z : ℍ) := ∑' d :
        {b : C.lift.group // ∃ g : C.lift.group, b = g*(a^k)*g⁻¹},
      E.indicator (fun _ => (1:ℝ)) (OrbitSurface.projection C.lift.group z) *
        radialKernel f (dist z (d.val • z))
    let L := translationLength (a:SL(2,ℝ))
    IntegrableOn classTerm (OrbitSurface.fundamentalDomain C.lift.group) volume ∧
      (∫ z in OrbitSurface.fundamentalDomain C.lift.group, classTerm z) =
        L/(2*Real.sinh (((k:ℝ)*L)/2))* f ((k:ℝ)*L) := by
  intro E classTerm L
  let A := (a : SL(2,ℝ))
  let Z := Subgroup.zpowers A
  let V := Subgroup.zpowers a
  let : DiscreteTopology Z := cyclic_discreteTopology A ha
  let : IsCancelSMul Z ℍ := cyclic_isCancelSMul A ha
  let D := OrbitSurface.fundamentalDomain Z
  let F := cyclicHyperbolicKernel A ha f k
  let w := E.indicator (fun _ => (1:ℝ))
  have hZmap : V.map C.lift.group.subtype = Z := MonoidHom.map_zpowers _ _
  let e : V ≃* Z :=
    (V.equivMapOfInjective C.lift.group.subtype Subtype.val_injective).trans
      (MulEquiv.subgroupCongr hZmap)
  have he (b : V) (z : ℍ) : (e b) • z = b • z := rfl
  have hFV : IsFundamentalDomain V D volume := by
    refine IsFundamentalDomain.mk' (OrbitSurface.measurable_fundamentalDomain Z).nullMeasurableSet
      fun z => ?_
    obtain ⟨b,hb,hUnique⟩ := OrbitSurface.fundamentalDomain_existsUnique Z z
    refine ⟨e.symm b, ?_, ?_⟩
    · simpa only [← he,e.apply_symm_apply] using hb
    · intro c hc
      apply e.injective
      rw [e.apply_symm_apply]
      apply hUnique (e c)
      change (e c) • z ∈ D
      rw [he]
      exact hc
  have hCent : Subgroup.centralizer ({a^k} : Set C.lift.group) = V := by
    ext d
    rw [Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro hd
      obtain ⟨m,hm⟩ := (commute_iff_zpow_of_primitive_root C.lift.group
        (a^k) a ha hPrim k hk rfl d).mp hd
      exact ⟨m,hm.symm⟩
    · rintro ⟨m,rfl⟩
      exact ((Commute.refl a).zpow_left m).pow_right k
  have hFD : IsFundamentalDomain (Subgroup.centralizer ({a^k} : Set C.lift.group)) D volume := by
    rw [hCent]
    exact hFV
  obtain ⟨hFi,hRow⟩ := actual_hyperbolic_orbital_row A ha f hSmooth hComp k hk
  have hArea : MeasurePreserving (OrbitSurface.projection Z) (volume.restrict D)
      (OrbitSurface.area Z) :=
    ⟨OrbitSurface.measurable_projection Z,
      (OrbitSurface.area_eq_map_restrict Z (OrbitSurface.isFundamentalDomain Z)).symm⟩
  have hK : Measurable (radialKernel f) :=
    measurable_radial_kernel f (hSmooth.continuous_deriv (by simp)).measurable
  have hw : Measurable w := measurable_const.indicator
    (isOpen_compl_retainedSourceCuspLocus C Y).measurableSet.of_compl
  have haPow : 2 < |Matrix.trace ((a^k : C.lift.group):SL(2,ℝ)).val| := by
    rw [Subgroup.coe_pow]
    exact trace_hyperbolic_positive_power A ha k hk
  have hVal (z : ℍ) : w (OrbitSurface.projection C.lift.group z) *
      radialKernel f (dist z ((a^k:C.lift.group) • z)) = F (OrbitSurface.projection Z z) := by
    have hProj := cyclicHyperbolicKernel_projection A ha f k z
    change F (OrbitSurface.projection Z z) = _ at hProj
    rw [hProj]
    change w (OrbitSurface.projection C.lift.group z) *
      radialKernel f (dist z ((a^k:C.lift.group) • z)) =
        radialKernel f (dist z ((a^k:C.lift.group) • z))
    by_cases h : OrbitSurface.projection C.lift.group z ∈ E
    · simp only [w, indicator_of_mem h, one_mul]
    · rw [source_hyperbolic_kernel_zero_on_removed C f T Y hY hSupp (a^k) haPow z h,
        mul_zero]
  have hInt : IntegrableOn (fun z : ℍ => w (OrbitSurface.projection C.lift.group z) *
      radialKernel f (dist z ((a^k:C.lift.group) • z))) D volume := by
    have hPull : IntegrableOn (fun z => F (OrbitSurface.projection Z z)) D volume :=
      hArea.integrable_comp_of_integrable hFi
    exact hPull.congr_fun (fun z _ => (hVal z).symm)
      (OrbitSurface.measurable_fundamentalDomain Z)
  obtain ⟨hClassInt,hClass⟩ := signed_deck_conjugacy_class_unfolding C.lift.group (a^k)
    (radialKernel f) hK w hw D hFD hInt
  refine ⟨hClassInt,hClass.trans ?_⟩
  rw [setIntegral_congr_fun (OrbitSurface.measurable_fundamentalDomain Z) (fun z _ => hVal z)]
  rw [← integral_map hArea.measurable.aemeasurable hFi.aestronglyMeasurable,hArea.map_eq]
  exact hRow

end WP.V5.AmbientSpectral
