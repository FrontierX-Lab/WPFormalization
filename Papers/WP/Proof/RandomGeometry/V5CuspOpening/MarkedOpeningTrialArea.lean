import Papers.WP.Proof.RandomGeometry.V5CuspOpening.MarkedOpeningTrialCore
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.Geometry

/-! The support-area budget on the same positive physical convex core. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

open Set MeasureTheory Topology
open scoped UpperHalfPlane ENNReal

namespace WP.V5.CuspOpening

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

local instance markedOpeningAreaFree (ρ : MarkedRepresentation P L) :
    IsCancelSMul (Deck (markedImage ρ)) ℍ :=
  native_free_of_torsionFree (Deck (markedImage ρ)) (markedImage ρ).property.2

/-- The support of the actual lift inside the same representation's actual
closed core and Dirichlet domain. -/
def openingTrialArea (o : ℍ) (p : OpeningRepresentation R × C(ℍ,ℝ)) : ℝ≥0∞ :=
  volume {z : ℍ | (p.1,z) ∈ openingDirichlet o ∧
    z ∈ CoreCover.coreDomain p.1.val.hom.range ∧ p.2 z ≠ 0}

theorem measurable_opening_trial_area (o : ℍ) :
    letI : MeasurableSpace C(ℍ,ℝ) := borel _
    Measurable (openingTrialArea (R:=R) o) := by
  let : MeasurableSpace C(ℍ,ℝ) := borel _
  let : BorelSpace C(ℍ,ℝ) := ⟨rfl⟩
  let X := OpeningRepresentation R × C(ℍ,ℝ)
  let T : Set (X × ℍ) := {q | (q.1.1,q.2) ∈ openingDirichlet o ∧
    q.2 ∈ CoreCover.coreDomain q.1.1.val.hom.range ∧ q.1.2 q.2 ≠ 0}
  have hR : Measurable (fun q : X × ℍ => (q.1.1,q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hV : Measurable (fun q : X × ℍ => q.1.2 q.2) :=
    continuous_eval.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hT : MeasurableSet T := ((measurableSet_opening_dirichlet o).preimage hR).inter
    ((measurableSet_opening_core.preimage hR).inter (measurableSet_eq_fun hV measurable_const).compl)
  exact measurable_measure_prodMk_left (ν := (volume : Measure ℍ)) hT

/-- The same physical core-area budget on a fixed marked slice. -/
def markedOpeningTrialArea (o : ℍ) (p : MarkedRepresentation P L × C(ℍ,ℝ)) : ℝ≥0∞ :=
  openingTrialArea o (openingRepresentationOfMarked p.1,p.2)

theorem measurable_marked_opening_trial_area (o : ℍ) :
    letI : MeasurableSpace C(ℍ,ℝ) := borel _
    Measurable (markedOpeningTrialArea (P:=P) (L:=L) o) :=
  (measurable_opening_trial_area o).comp
    ((continuous_opening_representation_of_marked.measurable.comp measurable_fst).prodMk measurable_snd)

/-- The jointly Borel budget reads the intrinsic support area of the same
complete-quotient trial, restricted to its projected closed core. -/
theorem marked_opening_trial_area_readout (ρ : MarkedRepresentation P L)
    (l : SL2Lift (Deck (markedImage ρ))) (o : ℍ)
    (φ : C(OrbitSurface l.group,ℝ)) :
    letI := lift_discrete (Deck (markedImage ρ)) l
    letI := lift_free (Deck (markedImage ρ)) l
    markedOpeningTrialArea o (ρ,φ.comp ⟨OrbitSurface.projection l.group,
      OrbitSurface.continuous_projection l.group⟩) =
      OrbitSurface.area l.group ((OrbitSurface.projection l.group '' CoreCover.coreDomain ρ.val.hom.range)
        ∩ Function.support φ) := by
  let := lift_discrete (Deck (markedImage ρ)) l
  let := lift_free (Deck (markedImage ρ)) l
  let K := CoreCover.coreDomain ρ.val.hom.range
  let Q := ConvexDomain.imageDomain l.group K
  have hInv : ConvexDomain.Invariant l.group K := WP.V5.Stage1.FGCore.core_invariant (Deck (markedImage ρ)) l
  have hQ : MeasurableSet Q :=
    (ConvexDomain.imageDomain_closed l.group K hInv (CoreCover.coreDomain_closed _)).measurableSet
  have hS : MeasurableSet (Function.support φ) :=
    (measurableSet_eq_fun φ.continuous.measurable measurable_const).compl
  change _ = OrbitSurface.area l.group (Q ∩ Function.support φ)
  rw [area_eq_volume_dirichletLift l.group o _ (hQ.inter hS)]
  unfold markedOpeningTrialArea openingTrialArea dirichletLift
  congr 1
  ext z
  have hD : (ρ,z) ∈ markedOpeningDirichlet o ↔ z ∈ dirichletCell l.group o :=
    Set.ext_iff.mp (marked_opening_dirichlet_section ρ l o) z
  have hK : z ∈ K ↔ OrbitSurface.projection l.group z ∈ Q :=
    (Set.ext_iff.mp (ConvexDomain.preimage_imageDomain l.group K hInv) z).symm
  change ((ρ,z) ∈ markedOpeningDirichlet o ∧ z ∈ K ∧ φ (OrbitSurface.projection l.group z) ≠ 0) ↔
    z ∈ dirichletCell l.group o ∩ OrbitSurface.projection l.group ⁻¹' (Q ∩ Function.support φ)
  rw [hD,hK]
  rfl

end WP.V5.CuspOpening
