import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.GraftRecover

/-! The root coupling is carried by a measurable graph on the literal seed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase

open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry
open MeasureTheory Set Function

open RootForestAddresses SourceConstruction

theorem recover_other (s : Shape) (i : LeafNodeIndex s) (f : LeafNodeIndex s → FiniteTree)
    (j : LeafNodeIndex s) (h : j ≠ i) :
    fillOther s ((blackNodeEquiv s).symm i) (fun k => f (blackNodeEquiv s k.val)) j = f j := by
  unfold fillOther
  rw [dite_eq_left ((blackNodeEquiv s).symm.injective.ne h)]
  exact congrArg f ((blackNodeEquiv s).apply_symm_apply _)

theorem recover_good (z : sourceSeed) (hz : goodInput z) :
    goodInput (recover (sourceGraft z)) := by
  rcases z with ⟨s,x,i,f,v⟩
  refine ⟨hz.1,?_⟩
  intro j
  let g := fillOther s ((blackNodeEquiv s).symm i) (fun k => f (blackNodeEquiv s k.val))
  change StrictAdmissible (Real.pi / 2) (g j).1 (g j).2
  by_cases h : j = i
  · subst j
    have he : g i = nullTree := by
      unfold g fillOther
      rw [dite_eq_right (not_not.mpr rfl)]
    rw [he]
    exact ⟨by positivity,by linarith [Real.pi_pos]⟩
  · unfold g
    rw [recover_other s i f j h]
    exact hz.2 j

theorem recover_trajectory (z : sourceSeed) :
    seedTrajectory (recover (sourceGraft z)) = seedTrajectory z := by
  rcases z with ⟨s,x,i,f,v⟩
  exact assemble_agree s x i _ f v.val (recover_other s i f)

theorem finite_tree_diagonal : MeasurableEq FiniteTree := by
  constructor
  let E (s : Shape) := Prod.map (Sigma.mk s : Coordinates s → FiniteTree)
    (Sigma.mk s : Coordinates s → FiniteTree)
  have hd : diagonal FiniteTree = ⋃ s, E s '' diagonal (Coordinates s) := by
    ext q
    constructor
    · rintro (h : q.1 = q.2)
      exact mem_iUnion.mpr ⟨q.1.1,(q.1.2,q.1.2),rfl,Prod.ext rfl h⟩
    · intro h
      obtain ⟨s,⟨x,y⟩,(he : x = y),rfl⟩ := mem_iUnion.mp h
      exact congrArg (Sigma.mk s) he
  rw [hd]
  apply MeasurableSet.iUnion
  intro s
  have he := finiteTree_inclusion_embedding s
  exact (he.prodMap he).measurableSet_image.mpr measurableSet_diagonal

theorem trajectory_diagonal : MeasurableEq Trajectory := by
  let _ : MeasurableEq FiniteTree := finite_tree_diagonal
  constructor
  change MeasurableSet {p : Trajectory × Trajectory | p.1 = p.2}
  have he (p : Trajectory × Trajectory) :
      p.1 = p.2 ↔ ∀ n : ℕ, (p.1 n).1 = (p.2 n).1 ∧ (p.1 n).2.1 = (p.2 n).2.1 ∧
        (p.1 n).2.2 = (p.2 n).2.2 :=
    ⟨fun h n => by rw [h]; simp, fun h => funext fun n =>
      Prod.ext (h n).1 (Prod.ext (h n).2.1 (h n).2.2)⟩
  simp_rw [he]
  apply measurableSet_setOfPred.mpr
  apply Measurable.forall
  intro n
  have h : Measurable (fun v : Trajectory => v n) := measurable_pi_apply n
  exact ((h.comp measurable_fst).fst.eq (h.comp measurable_snd).fst).and
    (((h.comp measurable_fst).snd.fst.eq (h.comp measurable_snd).snd.fst).and
      ((h.comp measurable_fst).snd.snd.eq (h.comp measurable_snd).snd.snd))

def onGraph (q : Spine 0 × RootInfiniteSeed) : Prop :=
  RootPortRed q.2.1 ∧ goodInput (recover q.2) ∧ q.1.val = seedTrajectory (recover q.2)

theorem measurableSet_onGraph : MeasurableSet {q | onGraph q} := by
  let _ : MeasurableEq Trajectory := trajectory_diagonal
  have hr : Measurable (fun d : RootInfiniteSeed => RootPortRed d.1) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro p
    exact measurable_const (a := RootPortRed p)
  apply measurableSet_setOfPred.mpr
  exact (hr.comp measurable_snd).and
    ((measurableSet_goodInput.mem.comp (measurable_recover.comp measurable_snd)).and
      ((measurable_subtype_coe.comp measurable_fst).eq
        (measurable_seedTrajectory.comp (measurable_recover.comp measurable_snd))))

theorem onGraph_represents (q : Spine 0 × RootInfiniteSeed) (h : onGraph q) :
    RootRepresents q.1 q.2 := by
  have he := sourceGraft_recover q.2 h.1
  let z := recover q.2
  have hh : RootRepresents q.1 (sourceGraft z) := assemble_represents z.1 z.2.1 z.2.2.1
    z.2.2.2.1 z.2.2.2.2 h.2.1.1 h.2.1.2 q.1 h.2.2
  exact he ▸ hh

end WP.V5.Brownian.BC.P0AuthorRebase
