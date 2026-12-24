import Papers.WP.Proof.Geometry.ActualUniformInjectivity.ThickProtection.Frames

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivity
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Spectral.RelativeCollar WP.V5.Spectral.CollarInflation WP.V5.Spectral.ModifiedArea
open WP.V5.Spectral.ShortCollarSelection WP.V5.Stage1.FermiCollar
open WP.V5.Spectral.UniformInjectivityPath Set Metric
open Axial Axial.Classification FreeLoops
open scoped UpperHalfPlane MatrixGroups BigOperators

/-- A true deck-translated selected frame still maps to the SAME whole
four-b quotient core. No choice of sheet changes the original class. -/
lemma mem_four_of_translated_frame (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (c : Classes.Primitive Γ) (g : Γ) (x : ℍ)
    (hf : oldFermiDensity (translationLength (classDeck Γ c))
      (frameRadial ((g:SL(2,ℝ))*conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c)) x)≤4*collarB) :
    OrbitSurface.projection Γ x∈fourBuffer Γ c := by
  let A := conjugator (classDeck Γ c) (classDeck_hyperbolic Γ c)
  let P := (g:SL(2,ℝ))*A
  let ell := translationLength (classDeck Γ c)
  have hell : ell≠0 := (translationLength_pos _ (classDeck_hyperbolic Γ c)).ne'
  let e := (physicalFermiHomeomorph ell hell).trans (Homeomorph.smul P)
  let p := e.symm x
  have hp : P • fermiPoint p.1 (ell*p.2)=x := e.apply_symm_apply x
  refine ⟨p,hf,?_⟩
  change OrbitSurface.projection Γ (A • fermiPoint p.1 (ell*p.2))=OrbitSurface.projection Γ x
  calc
    _ = OrbitSurface.projection Γ ((g:SL(2,ℝ)) • (A • fermiPoint p.1 (ell*p.2))) :=
      (OrbitSurface.projection_smul Γ g _).symm
    _ = _ := by rw [←mul_smul];exact congrArg (OrbitSurface.projection Γ) hp

variable {Gamma : SurfaceGroup}{n : ℕ}(C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- A fixed REAL H2 protection radius keeps every individual original
collar multiplier equal to one outside its whole four-b core. The support
is the true three-b profile plateau, not the larger compact cutoff set. -/
theorem relative_collar_one_near_away_four (c : Classes.Primitive C.lift.group)
    (_hc : Classes.length C.lift.group c≤collarDelta) (x w : ℍ)
    (hx : OrbitSurface.projection C.lift.group x∉fourBuffer C.lift.group c)
    (hw : dist x w<protectionRadius) :
    RelativeCollar.relativeFactor C c (OrbitSurface.projection C.lift.group w)=1 := by
  classical
  let q := OrbitSurface.projection C.lift.group w
  by_cases hbuf : q∈classBufferedRegion C.lift.group c
  · let p := periodCoordinate C c q hbuf
    have hspec := periodCoordinate_spec C c q hbuf
    let ell := translationLength (classDeck C.lift.group c)
    have hell : 0<ell := translationLength_pos _ (classDeck_hyperbolic C.lift.group c)
    by_cases hlarge : 3*collarB≤oldFermiDensity ell p.1
    · rw [RelativeCollar.relativeFactor,dite_eq_left hbuf,
        inflated_density_eq_old _ _ collarB_positive hlarge,
        div_self (old_fermi_density_pos ell p.1 hell).ne',one_pow]
    · have hsmall : oldFermiDensity ell p.1<3*collarB := lt_of_not_ge hlarge
      let A := conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c)
      obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff C.lift.group
        (A • fermiPoint p.1 (ell*p.2)) w).mp hspec.2
      change (g:SL(2,ℝ)) • (A • fermiPoint p.1 (ell*p.2))=w at hg
      let P := (g:SL(2,ℝ))*A
      let e := (physicalFermiHomeomorph ell hell.ne').trans (Homeomorph.smul P)
      have he : e p=w := by
        change P • fermiPoint p.1 (ell*p.2)=w
        simpa only [P,mul_smul] using hg
      have hr : frameRadial P w=p.1 := by
        have hrad : (e.symm w).1=frameRadial P w := rfl
        rw [←hrad,e.symm_apply_eq.mpr he.symm]
      have hcontrol := frame_circumference_dist_control P ell hell.le x w
      rw [hr] at hcontrol
      have hExp := exp_dist_lt_four_thirds hw
      have hmul := mul_lt_mul_of_pos_right hsmall (Real.exp_pos (dist x w))
      have hf : oldFermiDensity ell (frameRadial P x)≤4*collarB := by
        nlinarith [mul_lt_mul_of_pos_left hExp (show 0<3*collarB by positivity [collarB_positive])]
      exact False.elim (hx (mem_four_of_translated_frame C.lift.group c g x hf))
  · exact RelativeCollar.relativeFactor_eq_one_outside C c q hbuf

/-- The complete finite catalogue is unchanged on the SAME fixed ball,
without any dependence on how many original short curves occur. -/
theorem global_collar_one_near_thick (x w : ℍ)
    (hx : ∀c : Classes.Primitive C.lift.group, Classes.length C.lift.group c≤collarDelta →
      OrbitSurface.projection C.lift.group x∉fourBuffer C.lift.group c)
    (hw : dist x w<protectionRadius) :
    GlobalCollarFactor.globalFactor C (OrbitSurface.projection C.lift.group w)=1 := by
  have hh : ∀c∈sourceShortClasses C,
      RelativeCollar.relativeFactor C c (OrbitSurface.projection C.lift.group w)=1 := by
    intro c hc
    have hlen := (mem_allShortClasses C.lift.group (source_actual_area_finite C) c).mp hc
    exact relative_collar_one_near_away_four C c hlen x w (hx c hlen) hw
  have hs : ∑c∈sourceShortClasses C,
      (RelativeCollar.relativeFactor C c (OrbitSurface.projection C.lift.group w)-1)=0 :=
    Finset.sum_eq_zero fun c hc => by rw [hh c hc,sub_self]
  rw [GlobalCollarFactor.globalFactor,hs,add_zero]
end WP.V5.Spectral.UniformInjectivity
