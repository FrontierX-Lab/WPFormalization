import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.CuspCount
import Papers.WP.Proof.Local.CoreEndsDictionary.Parabolic
import Papers.WP.Proof.Geometry.ActualCuspOccupationEvent
import Papers.WP.Proof.Geometry.CanonicalUnitCuspTrimming

/-! Standard truncation depth in the same complete quotient of the side
stabilizer. Unit holocycles and the physical root are both retained. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Local.Joint WP.V5.Local.DeckPathBorel WP.V5.Local.AxisIntersection
open WP.V5.Stage1 WP.V5.Local.CoreEndsDictionary
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

/-- An actual lifted point is farther than t into the standard cusp
region of this same complete quotient. -/
def groupDeepCusp (H : SurfaceGroup) (x : ℍ) (t : ℝ) : Prop :=
  ∃ g : PSL2, g ∈ H.val.group ∧
    g ≠ 1 ∧ ¬IsAxial g ∧ dist x (g • x) < 2 * Real.arsinh (Real.exp (-t) / 2)

theorem measurableSet_groupDeepCusp :
    MeasurableSet {q : (SurfaceGroup × ℍ) × ℝ | groupDeepCusp q.1.1 q.1.2 q.2} := by
  let X := ((SurfaceGroup × ℍ) × ℝ) × PSL2
  have hne : MeasurableSet {r : X | r.2 ≠ 1} :=
    (measurableSet_eq_fun measurable_snd measurable_const).compl
  have hNonax : MeasurableSet {r : X | ¬IsAxial r.2} :=
    (measurableSet_isAxial.preimage measurable_snd).compl
  have hRoot : Measurable (fun r : X => r.1.1.2) := measurable_fst.fst.snd
  have hdist : Measurable (fun r : X => dist r.1.1.2 (r.2 • r.1.1.2)) :=
    hRoot.dist (measurable_snd.smul hRoot)
  have hThreshold : Measurable (fun r : X => 2 * Real.arsinh (Real.exp (-r.1.2) / 2)) :=
    measurable_const.mul (Real.continuous_arsinh.measurable.comp
      ((Real.continuous_exp.measurable.comp measurable_fst.snd.neg).div_const 2))
  exact measurableSet_exists_deck (fun q : (SurfaceGroup × ℍ) × ℝ => q.1.1)
    measurable_fst.fst _ (hne.inter (hNonax.inter (measurableSet_lt hdist hThreshold)))

/-- The root depth is evaluated in the actual side stabilizer. -/
def waistSideDeepCusp (p : WaistSideRoot) (t : ℝ) : Prop :=
  groupDeepCusp (waistSideGroup p) p.val.2 t

theorem measurableSet_waistSideDeepCusp :
    MeasurableSet {q : WaistSideRoot × ℝ | waistSideDeepCusp q.1 q.2} :=
  measurableSet_groupDeepCusp.preimage
    (((measurable_waistSideGroup.comp measurable_fst).prodMk
      (measurable_snd.comp (measurable_subtype_coe.comp measurable_fst))).prodMk measurable_snd)

/-- Exact unit-horocycle normalization for the joint Borel test. For all
depths it agrees with the actual original horoball strips at height exp t
in the complete quotient of the same side group. -/
theorem groupDeepCusp_iff_standard_horoballs (H : SurfaceGroup) (l : SL2Lift (Deck H)) :
    let Γ := l.group
    ∃ g : ParabolicCuspClass Γ → primitiveParabolics Γ,
      ∃ P : ParabolicCuspClass Γ → SL(2, ℝ),
      (∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c) ∧
      (∀ c, inFrame (P c) (g c).val = unipotent 1 ∨ inFrame (P c) (g c).val = -unipotent 1) ∧
      ∀ (x : ℍ) (t : ℝ), groupDeepCusp H x t ↔
        WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ x ∈ ⋃ c,
          WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 (Real.exp t)) := by
  dsimp only
  let Γ := l.group
  let : DiscreteTopology Γ := CoherentLift.lift_discrete (Deck H) l
  let := CoherentLift.native_free_of_torsionFree (Deck H) H.property.2
  let : IsCancelSMul Γ ℍ := CoherentLift.lift_free (Deck H) l
  choose g P hClass hFrame using exists_unit_cusp_class_frame Γ
  refine ⟨g, P, hClass, hFrame, ?_⟩
  intro x t
  let b := Real.exp (-t)
  have hHeight : Real.exp t = 1 / b := by
    dsimp only [b]
    rw [Real.exp_neg, one_div, inv_inv]
  rw [hHeight, actual_cusp_occupation_iff_primitive_short_displacement Γ g P hClass hFrame b
    (Real.exp_pos _) x, primitive_short_parabolic_iff_short_parabolic Γ]
  constructor
  · rintro ⟨a, ha, hne, hax, hd⟩
    let u : Deck H := ⟨a, ha⟩
    let δ := l.equivalence.symm u
    have hδ : δ ≠ 1 := by
      intro he
      have h : u = 1 := by
        simpa only [δ, MulEquiv.apply_symm_apply, map_one] using congrArg l.equivalence he
      exact hne (congrArg (fun w : Deck H => (w : PSL2)) h)
    have hPar : IsParabolicPSL a := (parabolic_iff_not_axial_of_deck H a ha hne).mpr hax
    have hAct : (δ : SL(2, ℝ)) • x = a • x := by
      rw [← CoherentLift.lift_action (Deck H) l δ]
      simp only [δ, MulEquiv.apply_symm_apply]
      rfl
    refine ⟨δ, hδ, (lift_parabolic_iff H l δ hδ).mp ?_, hAct.symm ▸ hd⟩
    simpa only [δ, MulEquiv.apply_symm_apply] using hPar
  · rintro ⟨δ, hδ, hTr, hd⟩
    let a := (l.equivalence δ : PSL2)
    have hne : a ≠ 1 := by
      intro he
      apply hδ
      apply l.equivalence.injective
      rw [map_one]
      exact Subtype.ext he
    refine ⟨a, (l.equivalence δ).property, hne,
      (parabolic_iff_not_axial_of_deck H a (l.equivalence δ).property hne).mp
        ((lift_parabolic_iff H l δ hδ).mpr hTr), ?_⟩
    rw [CoherentLift.lift_action (Deck H) l δ x]
    exact hd

/-- The same standard-horoball characterization at the marked root. -/
theorem waistSideDeepCusp_iff_standard_horoballs (p : WaistSideRoot)
    (l : SL2Lift (Deck (waistSideGroup p))) :
    let Γ := l.group
    ∃ g : ParabolicCuspClass Γ → primitiveParabolics Γ,
      ∃ P : ParabolicCuspClass Γ → SL(2, ℝ),
      (∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c) ∧
      (∀ c, inFrame (P c) (g c).val = unipotent 1 ∨ inFrame (P c) (g c).val = -unipotent 1) ∧
      ∀ t : ℝ, waistSideDeepCusp p t ↔
        WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ p.val.2 ∈ ⋃ c,
          WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 (Real.exp t)) := by
  obtain ⟨g, P, hClass, hFrame, hDepth⟩ := groupDeepCusp_iff_standard_horoballs (waistSideGroup p) l
  exact ⟨g, P, hClass, hFrame, hDepth p.val.2⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
