import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SimpleWaistCuspAvoidance
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.HoroballClipping
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistSideStabilizer
import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity

/-! Each original side parabolic supplies its entire standard closed cusp
tail inside the same lifted side of the physical waist. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.AxisIntersection
open WP.V5.Local.WordGraphBorel WP.V5.Stage1
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.Axial.AxisClassification

/-- The side subgroup inherits a coherent lift from the SAME ambient lift. -/
def waistSideInheritedLift (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1)) :
    SL2Lift (Deck (waistSideGroup p)) := by
  let i : Deck (waistSideGroup p) →* Deck p.val.1.1 := Subgroup.inclusion (waistSideStabilizer_le p)
  let f := l.group.subtype.comp (l.equivalence.symm.toMonoidHom.comp i)
  apply CoherentLift.liftFromHom _ f
  intro a
  change (QuotientGroup.mk ((l.equivalence.symm (i a) : l.group) : SL(2, ℝ)) : PSL2) = (a : PSL2)
  rw [l.projects, MulEquiv.apply_symm_apply]
  rfl

private theorem waistSideInheritedLift_le (p : WaistSideRoot)
    (l : SL2Lift (Deck p.val.1.1)) : (waistSideInheritedLift p l).group ≤ l.group := by
  rintro _ ⟨b, rfl⟩
  exact (l.equivalence.symm ⟨b.val, waistSideStabilizer_le p b.property⟩).property

/-- Every actual Klein chord between two points of the lifted side stays
in that side. -/
theorem waistLiftSide_geodesicallyConvex (p : WaistSideRoot) :
    GeodesicallyConvex (waistLiftSide p) := by
  let Γ := p.val.1.1
  let a := p.val.1.2
  let U := (translatedAxis Γ a)ᶜ
  let C := waistLiftSide p
  apply geodesicallyConvex_of_klein_convex
  apply convex_iff_segment_subset.mpr
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ w hw
  rw [segment_eq_image] at hw
  obtain ⟨r, hr, rfl⟩ := hw
  have he : connectedComponentIn U u = C := (connectedComponentIn_eq hu).symm
  have hc : clearWaistChord Γ a u v :=
    (clearWaistChord_iff_lift_component Γ a p.property.2.1 u v).mpr (he.symm ▸ hv)
  let f := kleinSegment u v
  have hCont : Continuous f :=
    (continuous_kleinSegment u).comp (continuous_const.prodMk continuous_id)
  have hU : range f ⊆ U := range_subset_iff.mpr hc
  have hF : range f ⊆ connectedComponentIn U u :=
    (isPreconnected_range hCont).subset_connectedComponentIn ⟨0, kleinSegment_zero u v⟩ hU
  have hM : f ⟨r, hr⟩ ∈ C := he ▸ hF (mem_range_self _)
  exact ⟨_, hM, klein_kleinSegment u v ⟨r, hr⟩⟩

private theorem inherited_waistSide_invariant (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1)) :
    Invariant (waistSideInheritedLift p l).group (waistLiftSide p) := by
  let H := waistSideGroup p
  let lH := waistSideInheritedLift p l
  intro b z hz
  obtain ⟨g, hg, he⟩ : (lH.equivalence b : PSL2) ∈ waistSideStabilizer p := (lH.equivalence b).property
  change g • waistLiftSide p = waistLiftSide p at hg
  change (b : SL(2, ℝ)) • z ∈ waistLiftSide p
  rw [← CoherentLift.lift_action (Deck H) lH b, ← he, ← hg]
  exact ⟨z, hz, rfl⟩

private theorem framedOpenHoroball_eq_unit_displacement (P A : SL(2, ℝ)) (t : ℝ)
    (hForm : inFrame P A = unipotent 1 ∨ inFrame P A = -unipotent 1) :
    framedOpenHoroball P t = displacementRegion A (Real.arsinh (Real.exp (-t) / 2)) := by
  let e := Real.arsinh (Real.exp (-t) / 2)
  have he : 0 < e := Real.arsinh_pos_iff.mpr (by positivity)
  have hH : |(1 : ℝ)| / (2 * Real.sinh e) = Real.exp t := by
    rw [abs_one, show Real.sinh e = Real.exp (-t) / 2 from Real.sinh_arsinh _, Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  rw [displacementRegion_horoball P A 1 e he hForm]
  ext z
  constructor
  · intro hz
    refine ⟨P⁻¹ • z, ?_, smul_inv_smul _ _⟩
    change |(1 : ℝ)| / (2 * Real.sinh e) < (P⁻¹ • z).im
    rw [hH]
    exact (Real.lt_log_iff_exp_lt (P⁻¹ • z).im_pos).mp hz
  · rintro ⟨w, hw, rfl⟩
    change t < Real.log (P⁻¹ • (P • w)).im
    rw [inv_smul_smul, Real.lt_log_iff_exp_lt w.im_pos, ← hH]
    exact hw

/-- Every entire standard closed cusp horoball of the actual side group
lies in the original open lifted side. This works at all original t ≥ 0
and keeps the horocycle itself strictly off the waist. -/
theorem closed_standard_cusp_subset_waistLiftSide
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (hSimple : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    (b : (waistSideInheritedLift p l).group) (P : SL(2, ℝ)) (t : ℝ) (ht : 0 ≤ t)
    (hb : inFrame P (b : SL(2, ℝ)) = unipotent 1 ∨ inFrame P (b : SL(2, ℝ)) = -unipotent 1) :
    closure (framedOpenHoroball P t) ⊆ waistLiftSide p := by
  let Γ := p.val.1.1
  let a := p.val.1.2
  let x := p.val.2
  let H := waistSideGroup p
  let lH := waistSideInheritedLift p l
  let A := l.equivalence.symm (⟨a, p.property.1⟩ : Deck Γ)
  let B : l.group := ⟨b.val, waistSideInheritedLift_le p l b.property⟩
  let U := (translatedAxis Γ a)ᶜ
  let E := closure (framedOpenHoroball P t)
  have hA : (l.equivalence A : PSL2) = a := by simp only [A, MulEquiv.apply_symm_apply]
  have hAvoid : E ⊆ U := by
    intro z hz hzT
    have hCut : z ∈ translatedAxis Γ (l.equivalence A : PSL2) := by simpa only [hA] using hzT
    have hL := lifted_simple_waist_height_le_half_inFrame Γ l A B
      (hA.symm ▸ p.property.2.1) (hA.symm ▸ hSimple) P hb z hCut
    have hzH : t ≤ Real.log (P⁻¹ • z).im := by
      change z ∈ closure (framedOpenHoroball P t) at hz
      rwa [closure_framedOpenHoroball] at hz
    have hOne : 1 ≤ (P⁻¹ • z).im := by
      have hh := Real.exp_le_exp.mpr (ht.trans hzH)
      rwa [Real.exp_zero, Real.exp_log (P⁻¹ • z).im_pos] at hh
    linarith only [hL, hOne]
  have hBne : b ≠ 1 := by
    intro he
    rw [he, Subgroup.coe_one, inFrame, mul_one, inv_mul_cancel] at hb
    rcases hb with hu | hu
    · have hh := congrArg (fun M : SL(2, ℝ) => M 0 1) hu
      change (0 : ℝ) = 1 at hh
      norm_num at hh
    · have hh := congrArg (fun M : SL(2, ℝ) => M 0 1) hu
      change (0 : ℝ) = -1 at hh
      norm_num at hh
  have hTrace : |Matrix.trace (b : SL(2, ℝ)).val| = 2 := by
    rw [← trace_inFrame P]
    exact signed_unipotent_abs_trace _ _ hb
  let e := Real.arsinh (Real.exp (-t) / 2)
  have he : 0 < e := Real.arsinh_pos_iff.mpr (by positivity)
  let := CoherentLift.native_free_of_torsionFree (Deck H) H.property.2
  let : IsCancelSMul lH.group ℍ := CoherentLift.lift_free (Deck H) lH
  obtain ⟨z, hzSide, hzMove⟩ := exists_small_parabolic_displacement_in_convex lH.group
    (waistLiftSide p) (inherited_waistSide_invariant p l) (waistLiftSide_geodesicallyConvex p)
    x (mem_connectedComponentIn p.property.2.2) b hBne hTrace (2 * e) (by positivity)
  have hzE : z ∈ E := subset_closure (by
    rw [framedOpenHoroball_eq_unit_displacement P b t hb]
    exact hzMove)
  have hE : IsPreconnected E := by
    change IsPreconnected (closure (framedOpenHoroball P t))
    rw [closure_framedOpenHoroball]
    have hSet : {z : ℍ | t ≤ (cuspCoordinates P z).2} =
        (cuspCoordinates P) ⁻¹' (univ ×ˢ Ici t) := by
      ext z
      simp
    rw [hSet, ← (cuspCoordinates P).image_symm]
    exact (isPreconnected_univ.prod isPreconnected_Ici).image _
      (cuspCoordinates P).symm.continuous.continuousOn
  have hComp := hE.subset_connectedComponentIn hzE hAvoid
  have hEq : connectedComponentIn U z = waistLiftSide p := (connectedComponentIn_eq hzSide).symm
  exact hComp.trans (le_of_eq hEq)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
