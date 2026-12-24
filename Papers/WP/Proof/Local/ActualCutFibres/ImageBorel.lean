import Papers.WP.Proof.Local.ActualCutFibres.NormalBorelGoals
import Papers.WP.Proof.Local.BallBorel.ClassicalTopology

/-! TRUE actual image-holonomy Borel map: continuous/countable reference-word
evaluation gives hit/miss preimages. Only the already approved fixed Chabauty
second-countability input is reused. No selector or statistic is a premise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Topology TopologicalSpace
namespace WP.V5.ActualCutFibres
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)

local instance totalRepresentationMeasurable (Z : Set (Fin n)) :
    MeasurableSpace (TotalRepresentation P Z) := borel (TotalRepresentation P Z)
local instance totalRepresentationBorel (Z : Set (Fin n)) :
    BorelSpace (TotalRepresentation P Z) := ⟨rfl⟩

theorem continuous_holonomy_eval (b : Deck R.val) :
    Continuous (fun rho : FN.Representation R => rho.hom b) :=
  (continuous_apply b).comp continuous_induced_dom

theorem continuous_total_holonomy_eval (Z : Set (Fin n)) (b : Deck R.val) :
    Continuous (fun rho : TotalRepresentation P Z => rho.val.2.hom b) :=
  (continuous_holonomy_eval b).comp (continuous_snd.comp continuous_subtype_val)

def totalImageState {Z : Set (Fin n)} (rho : TotalRepresentation P Z) : SubgroupState :=
  (totalRepresentedCoreGroup P rho).val.val

theorem totalImage_hit_eq (Z : Set (Fin n)) (U : Set PSL2) :
    (totalImageState P (Z:=Z)) ⁻¹' hit U =
      ⋃ b : Deck R.val, {rho : TotalRepresentation P Z | rho.val.2.hom b∈U} := by
  ext rho
  constructor
  · rintro ⟨x,hx,hu⟩
    obtain ⟨b,rfl⟩ := hx
    exact Set.mem_iUnion.mpr ⟨b,hu⟩
  · intro hh
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hh
    exact ⟨rho.val.2.hom b,⟨b,rfl⟩,hb⟩

theorem measurable_preimage_totalImage_hit (Z : Set (Fin n)) (U : Set PSL2)
    (hU : MeasurableSet U) :
    MeasurableSet ((totalImageState P (Z:=Z)) ⁻¹' hit U) := by
  rw [totalImage_hit_eq]
  exact MeasurableSet.iUnion fun b => hU.preimage (continuous_total_holonomy_eval P Z b).measurable

theorem measurable_preimage_totalImage_miss (Z : Set (Fin n)) (K : Set PSL2)
    (hK : MeasurableSet K) :
    MeasurableSet ((totalImageState P (Z:=Z)) ⁻¹' miss K) := by
  have he : miss K=(hit K)ᶜ := by
    ext Gamma
    change Disjoint (Gamma.group : Set PSL2) K ↔ ¬((Gamma.group : Set PSL2)∩K).Nonempty
    constructor
    · intro hd hh
      obtain ⟨x,hx,hk⟩ := hh
      exact Set.disjoint_left.mp hd hx hk
    · intro hn
      exact Set.disjoint_left.mpr (fun x hx hk => hn ⟨x,hx,hk⟩)
  rw [he,Set.preimage_compl]
  exact (measurable_preimage_totalImage_hit P Z K hK).compl

/-- Whole actual word-image state map, with the original topological Borel
source and exact original Chabauty Borel target. -/
theorem measurable_totalImageState (Z : Set (Fin n)) :
    Measurable (fun rho : TotalRepresentation P Z => totalImageState P rho) := by
  let := BallBorel.ClassicalTopology.secondCountableSubgroupState
  have hb : (inferInstance : MeasurableSpace SubgroupState)=
      MeasurableSpace.generateFrom chabautySubbasis := borel_eq_generateFrom_of_subbasis rfl
  have hm : @Measurable (TotalRepresentation P Z) SubgroupState
      (borel (TotalRepresentation P Z)) (MeasurableSpace.generateFrom chabautySubbasis)
      (fun rho : TotalRepresentation P Z => totalImageState P rho) := by
    apply measurable_generateFrom
    rintro S (⟨U,hU,rfl⟩ | ⟨K,hK,rfl⟩)
    · exact measurable_preimage_totalImage_hit P Z U hU.measurableSet
    · exact measurable_preimage_totalImage_miss P Z K hK.isClosed.measurableSet
  exact Eq.mp (congrArg (fun m : MeasurableSpace SubgroupState =>
    @Measurable (TotalRepresentation P Z) SubgroupState (borel (TotalRepresentation P Z)) m
      (fun rho : TotalRepresentation P Z => totalImageState P rho)) hb.symm) hm

/-- Goal1 is PROVED, not a new normal source field. The core-interior witness
comes from the SAME mixed-admissible rho; no Borel-locus claim is required. -/
theorem totalGroupMapBorel_proved (Z : Set (Fin n)) : TotalGroupMapBorelTarget P Z := by
  exact (measurable_totalImageState P Z).subtype_mk.subtype_mk

end WP.V5.ActualCutFibres
