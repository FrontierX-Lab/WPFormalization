import Papers.WP.Proof.Geometry.ActualUniformInjectivity.LocalModels.CapWindow
import Papers.WP.Proof.Geometry.ActualRegularizationCore.ProjectionBall

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivity
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open Axial Axial.Classification Axial.Uniqueness Axial.PrimitiveRoots
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.RegularizationCore
open WP.V5.Spectral.CollarInflation WP.V5.Spectral.UniformCusps WP.V5.Spectral.SourceCuspFilling
open WP.V5.Stage1.FermiCollar Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups

/-- The original four-b collar core, strictly inside the proved six-b
buffer. It uses the same actual deck, conjugator and physical period. -/
def fourBuffer (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (c : Classes.Primitive Γ) : Set (OrbitSurface Γ) :=
  actualFermiMap Γ (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
    (translationLength (classDeck Γ c)) ''
      {p : ℝ×ℝ | oldFermiDensity (translationLength (classDeck Γ c)) p.1 ≤ 4*collarB}

/-- Exact diagonal displacement forces a much smaller circumference than
six-b. This provides a genuine buffer for the uniform local windows. -/
lemma small_fermi_circumference (ell r theta : ℝ) (hell : 0 < ell)
    (h : dist (fermiPoint r (ell*theta))
      (diagonal ell • fermiPoint r (ell*theta)) ≤ collarDelta) :
    oldFermiDensity ell r < 4*collarB := by
  have hc : Real.cosh (dist (fermiPoint r (ell*theta))
      (diagonal ell • fermiPoint r (ell*theta))) ≤ Real.cosh collarDelta :=
    Real.cosh_le_cosh.mpr (by
      simpa only [abs_of_nonneg dist_nonneg,abs_of_pos collarDelta_positive] using h)
  have hd : Real.cosh collarDelta = 1+2*(Real.sinh (collarDelta/2))^2 := by
    have ht := Real.cosh_two_mul (collarDelta/2)
    rw [show 2*(collarDelta/2)=collarDelta by ring] at ht
    nlinarith [Real.cosh_sq_sub_sinh_sq (collarDelta/2)]
  rw [fermi_diagonal_cosh_displacement,hd] at hc
  have hv : 0 ≤ Real.sinh (ell/2)*Real.cosh r := by positivity
  have hw : 0 ≤ Real.sinh (collarDelta/2) := by positivity [collarDelta_positive]
  have hs : Real.sinh (ell/2)*Real.cosh r ≤ Real.sinh (collarDelta/2) := by
    apply (sq_le_sq₀ hv hw).mp
    nlinarith
  have hlow := mul_le_mul_of_nonneg_right
    (Real.self_le_sinh_iff.mpr (half_pos hell).le) (Real.cosh_pos r).le
  have hupper := sinh_half_le_length collarDelta_positive collarDelta_lt_half.le
  have hdb := collarDelta_lt_b
  unfold oldFermiDensity
  linarith [collarB_positive]

lemma class_small_displacement_four (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (c : Classes.Primitive Γ) :
    classDisplacementImage Γ c collarDelta ⊆ fourBuffer Γ c := by
  rintro _ ⟨x,hx,rfl⟩
  let A : SL(2,ℝ) := classDeck Γ c
  have hA : 2 < |Matrix.trace A.val| := classDeck_hyperbolic Γ c
  let ell := translationLength A
  have hell : 0 < ell := translationLength_pos A hA
  let P := conjugator A hA
  let e := physicalFermiHomeomorph ell hell.ne'
  let p : ℝ×ℝ := e.symm (P⁻¹ • x)
  have hpoint : P • fermiPoint p.1 (ell*p.2)=x := by
    change P • e p=x
    rw [e.apply_symm_apply,smul_inv_smul]
  have hd : dist (fermiPoint p.1 (ell*p.2))
      (diagonal ell • fermiPoint p.1 (ell*p.2)) ≤ collarDelta := by
    change dist x (A • x) ≤ collarDelta at hx
    rw [←hpoint,displacement_via_conjugator A hA,inv_smul_smul,
      ←translationLength_eq_traceLength A hA] at hx
    exact hx
  refine ⟨p,(small_fermi_circumference ell p.1 p.2 hell hd).le,?_⟩
  change OrbitSurface.projection Γ (P • fermiPoint p.1 (ell*p.2))=_
  rw [hpoint]

/-- All hyperbolic powers enter the same original primitive four-b core. -/
theorem hyperbolic_small_four (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (gamma : Γ)
    (hgamma : 2 < |Matrix.trace (gamma:SL(2,ℝ)).val|) (z : ℍ)
    (hz : dist z ((gamma:SL(2,ℝ)) • z) < collarDelta) :
    ∃c : Classes.Primitive Γ, Classes.length Γ c ≤ collarDelta ∧
      OrbitSurface.projection Γ z ∈ fourBuffer Γ c := by
  obtain ⟨beta,m,hm,hprim,hbeta,hroot,_hlen⟩ := exists_primitive_root Γ gamma hgamma
  have hsmall : dist z ((beta:SL(2,ℝ)) • z) < collarDelta := by
    have hd := hyperbolic_displacement_le_pow (beta:SL(2,ℝ)) hbeta m hm z
    rw [hroot,Subgroup.coe_pow] at hz
    exact hd.trans_lt hz
  let u := primitiveAxis Γ beta hbeta hprim
  let c := Classes.classOf Γ u
  have hlen : Classes.length Γ c=translationLength (beta:SL(2,ℝ)) := by
    rw [Classes.length_classOf]
    rfl
  refine ⟨c,?_,?_⟩
  · rw [hlen]
    exact (translationLength_le_displacement (beta:SL(2,ℝ)) z).trans hsmall.le
  · apply class_small_displacement_four Γ c
    rw [classDisplacementImage_classOf Γ u beta rfl collarDelta]
    exact ⟨z,hsmall.le,rfl⟩

variable {Gamma : SurfaceGroup}{n : ℕ}(C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- ALL original parabolic powers at ANY smaller fixed depth, rather
than an outer stock tail with no coordinate margin. -/
theorem parabolic_small_at_depth (e : ℝ) (he : 0 < e) (gamma : C.lift.group)
    (hgamma : gamma ≠ 1) (ht : |Matrix.trace (gamma:SL(2,ℝ)).val|=2) (z : ℍ)
    (hz : dist z ((gamma:SL(2,ℝ)) • z) < min collarDelta e) :
    ∃j : Fin C.atlas.count, OrbitSurface.projection C.lift.group z ∈
      range (uniformTail C j e he) := by
  have hsmall : z ∈ displacementRegion gamma e := by
    have h := hz.trans_le (min_le_right _ _)
    change dist z ((gamma:SL(2,ℝ)) • z) < 2*e
    linarith
  obtain ⟨beta,hbeta,hzb⟩ := primitive_cusp_covers_parabolic_small_mover C.lift.group
    gamma hgamma ht e z hsmall
  let c : ParabolicCuspClass C.lift.group :=
    Quotient.mk (parabolicCuspSetoid C.lift.group) (⟨beta,hbeta⟩ : primitiveParabolics C.lift.group)
  obtain ⟨j,hj⟩ := (sourceCuspEquiv C).surjective c
  have hp : OrbitSurface.projection C.lift.group z ∈ cuspClassRegionAt C.lift.group e c := by
    rw [cuspClassRegionAt_mk]
    exact ⟨z,hzb,rfl⟩
  rw [←hj,sourceCuspEquiv_region,←uniform_tail_range C j e he] at hp
  exact ⟨j,hp⟩

/-- Genuine source-wide thick/core/cusp alternative, with four-b versus
six-b collar margin and any strictly inner chosen cusp depth. -/
theorem actual_three_region_cover (e : ℝ) (he : 0 < e) (z : ℍ) :
    (∃c : Classes.Primitive C.lift.group,
      Classes.length C.lift.group c ≤ collarDelta ∧
      OrbitSurface.projection C.lift.group z ∈ fourBuffer C.lift.group c) ∨
    (∃j : Fin C.atlas.count, OrbitSurface.projection C.lift.group z ∈ range (uniformTail C j e he)) ∨
    (∀gamma : C.lift.group, gamma ≠ 1 →
      min collarDelta e ≤ dist z ((gamma:SL(2,ℝ)) • z)) := by
  by_cases hlarge : ∀gamma : C.lift.group, gamma ≠ 1 →
      min collarDelta e ≤ dist z ((gamma:SL(2,ℝ)) • z)
  · exact Or.inr (Or.inr hlarge)
  push Not at hlarge
  obtain ⟨gamma,hne,hsmall⟩ := hlarge
  rcases lt_or_eq_of_le (abs_trace_ge_two_of_mem C.lift.group
    (gamma:SL(2,ℝ)) gamma.property) with hh|hp
  · exact Or.inl (hyperbolic_small_four C.lift.group gamma hh z
      (hsmall.trans_le (min_le_left _ _)))
  · exact Or.inr (Or.inl (parabolic_small_at_depth C e he gamma hne hp.symm z hsmall))

/-- The thick alternative supplies a REAL old isometric/area-preserving
quotient ball of the same positive radius, not a new-metric inj field. -/
theorem thick_original_ball (e : ℝ) (he : 0 < e) (z : ℍ)
    (hlarge : ∀gamma : C.lift.group, gamma ≠ 1 →
      min collarDelta e ≤ dist z ((gamma:SL(2,ℝ)) • z)) :
    Isometry (fun p : ball z (min collarDelta e/8) => OrbitSurface.projection C.lift.group (p:ℍ)) ∧
    MeasurePreserving (OrbitSurface.projection C.lift.group)
      (volume.restrict (ball z (min collarDelta e/8)))
      ((OrbitSurface.area C.lift.group).restrict
        (ball (OrbitSurface.projection C.lift.group z) (min collarDelta e/8))) :=
  original_projection_ball_of_large_movers C.lift.group z (min collarDelta e)
    (lt_min collarDelta_positive he) hlarge
/-- The actual four-b alternative carries the uniform window on its SAME
original physical chart. No new frame, primitive class or model is chosen. -/
theorem actual_four_buffer_window (c : Classes.Primitive C.lift.group)
    (q : OrbitSurface C.lift.group) (hq : q ∈ fourBuffer C.lift.group c) :
    let ell := translationLength (classDeck C.lift.group c)
    let P := conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c)
    ∃r theta : ℝ,
      actualFermiMap C.lift.group P ell (r,theta)=q ∧
      ∀z : ℂ, ‖z-(⟨WP.V5.Spectral.CollarGeometry.isothermalHeight ell r,theta⟩ : ℂ)‖ ≤
          collarWindowRadius collarB →
        (-(Real.pi/2) < ell*z.re ∧ ell*z.re < Real.pi/2) ∧
        (2*collarB)^2 ≤ (WP.V5.Spectral.CollarGeometry.isothermalInflatedDensity collarB ell z.re)^2 ∧
        (WP.V5.Spectral.CollarGeometry.isothermalInflatedDensity collarB ell z.re)^2 ≤ (6*collarB)^2 ∧
        |z.im-theta| ≤ 1/8 := by
  obtain ⟨p,hp,hpq⟩ := hq
  refine ⟨p.1,p.2,hpq,?_⟩
  intro z hz
  exact physical_collar_window collarB _ p.1 collarB_positive
    (translationLength_pos _ (classDeck_hyperbolic C.lift.group c)) hp p.2 z hz
end WP.V5.Spectral.UniformInjectivity
