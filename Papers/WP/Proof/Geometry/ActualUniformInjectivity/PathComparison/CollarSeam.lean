import Papers.WP.Proof.Geometry.ActualUniformInjectivity.LocalModels.ThinCover

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.CollarInflation
open WP.V5.Spectral.CollarGeometry WP.V5.Spectral.UniformInjectivity
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicCompactCore WP.V5.Stage1.FermiCollar
open Set Metric Axial Axial.Classification FreeLoops
open scoped UpperHalfPlane MatrixGroups
variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The ORIGINAL periodic collar chart has no collisions within angular
width less than one, including windows that cross the old chosen seam. -/
theorem collar_equal_of_angular_gap (hf : OrbitSurface.area Γ univ≠⊤)
    (c : Classes.Primitive Γ) (hc : Classes.length Γ c≤collarDelta)
    (p q : ℝ×ℝ)
    (hp : oldFermiDensity (translationLength (classDeck Γ c)) p.1≤6*collarB)
    (hq : oldFermiDensity (translationLength (classDeck Γ c)) q.1≤6*collarB)
    (hgap : |p.2-q.2|<1)
    (heq : actualFermiMap Γ (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
      (translationLength (classDeck Γ c)) p =
      actualFermiMap Γ (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
        (translationLength (classDeck Γ c)) q) : p=q := by
  let f := actualFermiMap Γ (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
    (translationLength (classDeck Γ c))
  have hperiod (r t : ℝ) : f (r,Int.fract t)=f (r,t) := by
    have h := (class_buffer_period_one Γ c r).sub_int_mul_eq (x:=t) (Int.floor t)
    simpa only [Int.fract,mul_one] using h
  have hh : f (p.1,Int.fract p.2)=f (q.1,Int.fract q.2) := by
    rw [hperiod,hperiod]
    exact heq
  have he := all_short_buffer_coordinates_injective Γ hf c ((mem_allShortClasses Γ hf c).mpr hc)
    (show (p.1,Int.fract p.2)∈_ from ⟨hp,Int.fract_nonneg _,Int.fract_lt_one _⟩)
    (show (q.1,Int.fract q.2)∈_ from ⟨hq,Int.fract_nonneg _,Int.fract_lt_one _⟩) hh
  have hr := congrArg (fun a : ℝ×ℝ => a.1) he
  change p.1=q.1 at hr
  have ht : Int.fract p.2=Int.fract q.2 := congrArg Prod.snd he
  obtain ⟨k,hk⟩ := Int.fract_eq_fract.mp ht
  have hab : |(k:ℝ)|<1 := by rwa [←hk]
  have hk0 : k=0 := by
    have hl : (-1:ℤ)<k := by exact_mod_cast (abs_lt.mp hab).1
    have hu : k<(1:ℤ) := by exact_mod_cast (abs_lt.mp hab).2
    omega
  have htheta : p.2=q.2 := by rw [hk0,Int.cast_zero] at hk;linarith
  exact Prod.ext hr htheta

/-- The genuine isothermal window is injective for EVERY angular
center. Its transverse strip and six-b inclusion are proved, not fields. -/
theorem physical_isothermal_window_injective (hf : OrbitSurface.area Γ univ≠⊤)
    (c : Classes.Primitive Γ) (hc : Classes.length Γ c≤collarDelta)
    (r theta : ℝ) (hr : oldFermiDensity (translationLength (classDeck Γ c)) r≤4*collarB) :
    InjOn (fun z : ℂ => actualFermiMap Γ
      (conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c))
      (translationLength (classDeck Γ c))
      (isothermalRadius (translationLength (classDeck Γ c)) z.re,z.im))
      (closedBall (⟨isothermalHeight (translationLength (classDeck Γ c)) r,theta⟩ : ℂ)
        (collarWindowRadius collarB)) := by
  let ell := translationLength (classDeck Γ c)
  have hell : 0<ell := translationLength_pos _ (classDeck_hyperbolic Γ c)
  intro z hz w hw heq
  have hz' := physical_collar_window collarB ell r collarB_positive hell hr theta z
    (by simpa only [mem_closedBall,dist_eq_norm] using hz)
  have hw' := physical_collar_window collarB ell r collarB_positive hell hr theta w
    (by simpa only [mem_closedBall,dist_eq_norm] using hw)
  have hfold (t : ℂ) (ht : -(Real.pi/2)<ell*t.re ∧ ell*t.re<Real.pi/2)
      (hb : (isothermalInflatedDensity collarB ell t.re)^2≤(6*collarB)^2) :
      oldFermiDensity ell (isothermalRadius ell t.re)≤6*collarB := by
    rw [isothermal_old_density_radius ell t.re hell.ne' ht]
    have hlo := isothermal_old_density_pos ell t.re hell ht
    have hF := inflated_density_bounds collarB (isothermalOldDensity ell t.re) collarB_positive
    change (inflatedDensity collarB (isothermalOldDensity ell t.re))^2≤_ at hb
    have hnon : 0 ≤ inflatedDensity collarB (isothermalOldDensity ell t.re) := by
      linarith [collarB_positive,hF.1]
    nlinarith [collarB_positive]
  have hgap : |z.im-w.im|<1 := by
    have hztheta := abs_le.mp hz'.2.2.2
    have hwtheta := abs_le.mp hw'.2.2.2
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have he := collar_equal_of_angular_gap Γ hf c hc
    (isothermalRadius ell z.re,z.im) (isothermalRadius ell w.re,w.im)
    (hfold z hz'.1 hz'.2.2.1) (hfold w hw'.1 hw'.2.2.1) hgap heq
  have hre : isothermalRadius ell z.re=isothermalRadius ell w.re := congrArg Prod.fst he
  have him : z.im=w.im := congrArg Prod.snd he
  have hzr := isothermal_height_radius ell z.re hell.ne' hz'.1
  have hwr := isothermal_height_radius ell w.re hell.ne' hw'.1
  apply Complex.ext
  · rw [←hzr,←hwr,hre]
  · exact him
end WP.V5.Spectral.UniformInjectivityPath
