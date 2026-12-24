import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.Group
import Papers.WP.Proof.Geometry.DirichletArea
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! Joint support-area readout of a continuous trial on the genuine old
finite WP tree. The Dirichlet cell uses every element of the actual
developed group, through its existing countable table of words. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.CuspOpening

open WP.V5.Local WP.V5.Stage1.CoherentLift
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.BC.CodeCoordinates WP.V5.Brownian.BC.GeneratorBorel
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet

/-- Literal closed Dirichlet comparison on the original old represented
surface, computed directly from the measured finite angle code. -/
def oldTreeDirichlet (o : ℍ) : Set (StrictFiniteTree 0 × ℍ) :=
  {p | ∀ w : FreeGroup ℕ, dist p.2 o ≤
    dist p.2 (FreeGroup.lift (generatorTable (.inl p.1.val)) w • o)}

/-- A fixed word of the canonical finite tree gives a measurable family
of actual deck transformations in their developed plane. -/
theorem measurable_old_tree_word (w : FreeGroup ℕ) :
    Measurable (fun t : StrictFiniteTree 0 => FreeGroup.lift (generatorTable (.inl t.val)) w) := by
  have hTable : Measurable (fun t : StrictFiniteTree 0 => generatorTable (.inl t.val)) :=
    Measurable.of_eval fun n =>
      (measurable_generatorTable n).comp (measurable_inl.comp measurable_subtype_coe)
  exact (measurable_word w).comp hTable

theorem measurableSet_old_tree_dirichlet (o : ℍ) : MeasurableSet (oldTreeDirichlet o) := by
  rw [show oldTreeDirichlet o =
      ⋂ w : FreeGroup ℕ, {p : StrictFiniteTree 0 × ℍ | dist p.2 o ≤
        dist p.2 (FreeGroup.lift (generatorTable (.inl p.1.val)) w • o)} by
    ext p
    simp [oldTreeDirichlet]]
  apply MeasurableSet.iInter
  intro w
  exact measurableSet_le (measurable_snd.dist measurable_const)
    (measurable_snd.dist (((measurable_old_tree_word w).comp measurable_fst).smul measurable_const))

/-- Each measured section is the actual Dirichlet cell of the coherent
old lift. The choice of coherent lift does not change this set. -/
theorem old_tree_dirichlet_section (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (o : ℍ) :
    Prod.mk t ⁻¹' oldTreeDirichlet o = dirichletCell (F.realize t).cusps.lift.group o := by
  let R := F.realize t
  let l := R.cusps.lift
  let D := R.geometry.atlas
  have hWords : (FreeGroup.lift (generatorTable (.inl t.val))).range = holonomyGroup D := by
    rw [FreeGroup.range_lift_eq_closure,actual_holonomyGroup_eq_table D]
  ext z
  constructor
  · intro hz a
    have ha : (l.equivalence a : PSL2) ∈
        (FreeGroup.lift (generatorTable (.inl t.val))).range := by
      rw [hWords]
      exact (l.equivalence a).property
    obtain ⟨w,hw⟩ := ha
    have h := hz w
    rw [hw,lift_action] at h
    exact h
  · intro hz w
    have hw : FreeGroup.lift (generatorTable (.inl t.val)) w ∈ holonomyGroup D := by
      rw [←hWords]
      exact ⟨w,rfl⟩
    let g : Representation.Deck (actualGroup R.geometry.atlas R.geometry.holonomy) :=
      ⟨_,hw⟩
    let a := l.equivalence.symm g
    have ha := lift_action _ l a o
    change (l.equivalence (l.equivalence.symm g) : PSL2) • o = (a : SL(2,ℝ)) • o at ha
    rw [l.equivalence.apply_symm_apply] at ha
    change dist z o ≤ dist z ((g : PSL2) • o)
    rw [ha]
    exact hz a

/-- The hyperbolic support area of a continuous lifted trial in the
actual old quotient. It uses the genuine closed cell, whose frontier
has measure zero. -/
def oldTreeTrialSupportArea (o : ℍ) (p : StrictFiniteTree 0 × C(ℍ,ℝ)) : ℝ≥0∞ :=
  volume {z | (p.1,z) ∈ oldTreeDirichlet o ∧ p.2 z ≠ 0}

theorem measurable_old_tree_trial_support_area (o : ℍ) :
    let _ : MeasurableSpace C(ℍ,ℝ) := borel _
    Measurable (oldTreeTrialSupportArea o) := by
  let _ : MeasurableSpace C(ℍ,ℝ) := borel _
  let _ : BorelSpace C(ℍ,ℝ) := ⟨rfl⟩
  let T : Set ((StrictFiniteTree 0 × C(ℍ,ℝ)) × ℍ) :=
    {q | (q.1.1,q.2) ∈ oldTreeDirichlet o ∧ q.1.2 q.2 ≠ 0}
  have hEval : Measurable (fun q : (StrictFiniteTree 0 × C(ℍ,ℝ)) × ℍ => q.1.2 q.2) :=
    continuous_eval.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hT : MeasurableSet T :=
    ((measurableSet_old_tree_dirichlet o).preimage
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).inter
      (measurableSet_eq_fun hEval measurable_const).compl
  exact measurable_measure_prodMk_left (ν := (volume : Measure ℍ)) hT

/-- The Borel area readout is exactly the support mass on the same
surface, for the actual lift of any continuous quotient trial. -/
theorem old_tree_trial_support_area_readout (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (o : ℍ) :
    let R := F.realize t
    let l := R.cusps.lift
    letI := R.cusps.discrete
    letI := R.cusps.free
    ∀ φ : C(OrbitSurface l.group,ℝ),
    oldTreeTrialSupportArea o (t, φ.comp
        ⟨OrbitSurface.projection l.group,OrbitSurface.continuous_projection l.group⟩) =
      OrbitSurface.area l.group (Function.support φ) := by
  let R := F.realize t
  let l := R.cusps.lift
  let _ := R.cusps.discrete
  let _ := R.cusps.free
  change ∀ φ : C(OrbitSurface l.group,ℝ),
    oldTreeTrialSupportArea o (t, φ.comp
        ⟨OrbitSurface.projection l.group,OrbitSurface.continuous_projection l.group⟩) =
      OrbitSurface.area l.group (Function.support φ)
  intro φ
  have hS : MeasurableSet (Function.support φ) :=
    (measurableSet_eq_fun φ.continuous.measurable measurable_const).compl
  rw [area_eq_map_restrict_dirichletCell l.group o,
    Measure.map_apply (OrbitSurface.measurable_projection l.group) hS,
    Measure.restrict_apply ((OrbitSurface.measurable_projection l.group) hS)]
  unfold oldTreeTrialSupportArea
  congr 1
  ext z
  change (z ∈ Prod.mk t ⁻¹' oldTreeDirichlet o ∧ φ (OrbitSurface.projection l.group z) ≠ 0) ↔ _
  rw [old_tree_dirichlet_section F t o]
  exact and_comm

end WP.V5.CuspOpening
