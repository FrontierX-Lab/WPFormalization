import Papers.WP.Proof.RandomGeometry.V5CuspOpening.MarkedOpeningTrialArea
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.MarkedOpeningTrialFrontier
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.MarkedOpeningTrialGraph
import Papers.WP.Proof.Geometry.CuspOpeningActualCoreCutoff
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The exact positive physical cutoff trial graph over marked groups. The
analytic projection can be taken in a concrete coordinate source without
selecting a test function or a varying coherent SL lift. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000

open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.CuspOpening

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Geometry.HyperbolicModel
open WP.V5.Spectral.PlanarCutoffs (originalRealLift)

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

local instance actualOpeningDeckFree (ρ : MarkedRepresentation P L) :
    IsCancelSMul (Deck (markedImage ρ)) ℍ :=
  native_free_of_torsionFree (Deck (markedImage ρ)) (markedImage ρ).property.2

/-- The actual lift in a continuous-function trial and the zero-extended
distributional-test lift are the same function. -/
private theorem opening_trial_plane_lift_eq (Γ : Subgroup SL(2,ℝ)) (φ : C(OrbitSurface Γ,ℝ)) :
    openingTrialPlaneLift (φ.comp ⟨OrbitSurface.projection Γ,OrbitSurface.continuous_projection Γ⟩) =
      originalRealLift Γ φ := by
  funext p
  by_cases h : 0 < p.2 <;> simp [openingTrialPlaneLift,originalRealLift,upperPlane,h]

/-- Pullback along the genuine orbit projection identifies the entire
frontier plateau condition, with no enumeration of boundary components. -/
theorem marked_opening_full_plateau_readout (ρ : MarkedRepresentation P L)
    (l : SL2Lift (Deck (markedImage ρ))) (φ : C(OrbitSurface l.group,ℝ)) :
    frontier (CoreCover.coreDomain ρ.val.hom.range) ⊆
      interior {z : ℍ | φ (OrbitSurface.projection l.group z) = 1} ↔
      ∃ U : Set (OrbitSurface l.group), IsOpen U ∧
        frontier (OrbitSurface.projection l.group '' CoreCover.coreDomain ρ.val.hom.range) ⊆ U ∧
        EqOn φ 1 U := by
  let π := OrbitSurface.projection l.group
  let K := CoreCover.coreDomain ρ.val.hom.range
  let Q := ConvexDomain.imageDomain l.group K
  have hInv : ConvexDomain.Invariant l.group K := WP.V5.Stage1.FGCore.core_invariant (Deck (markedImage ρ)) l
  have hFront : π ⁻¹' frontier Q = frontier K := ConvexDomain.preimage_frontier _ _ hInv
  change frontier K ⊆ interior {z : ℍ | φ (π z) = 1} ↔
    ∃ U : Set (OrbitSurface l.group), IsOpen U ∧ frontier Q ⊆ U ∧ EqOn φ 1 U
  constructor
  · intro h
    let V : Set ℍ := interior {z : ℍ | φ (π z) = 1}
    refine ⟨π '' V,(OrbitSurface.isOpenQuotientMap_projection l.group).isOpenMap _ isOpen_interior,?_,?_⟩
    · intro q hq
      obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective l.group q
      exact ⟨z,h (hFront ▸ (show z ∈ π ⁻¹' frontier Q from hq)),rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      have hzOne : z ∈ {z : ℍ | φ (π z) = 1} := interior_subset hz
      exact hzOne
  · rintro ⟨U,hU,hFU,hOne⟩
    intro z hz
    have hz' : z ∈ π ⁻¹' frontier Q := (Set.ext_iff.mp hFront z).mpr hz
    have hSub : π ⁻¹' U ⊆ {z : ℍ | φ (π z) = 1} :=
      fun y hy => hOne (show π y ∈ U from hy)
    exact interior_maximal hSub (hU.preimage (OrbitSurface.continuous_projection l.group)) (hFU hz')

/-- The positive trial graph enforces the original range, regularity,
full frontier condition, support area, and complete Dirichlet energy. -/
def openingCutoffTrials (o : ℍ) (a E : ℝ≥0∞) : Set (OpeningRepresentation R × C(ℍ,ℝ)) :=
  {p | p ∈ openingTrialValues ∧
    LocallyLipschitzOn upperPlane (openingTrialPlaneLift p.2) ∧
    frontier (CoreCover.coreDomain p.1.val.hom.range) ⊆ interior {z : ℍ | p.2 z = 1} ∧
    openingTrialArea o p ≤ a ∧ openingTrialEnergy o p ≤ E}

theorem measurableSet_opening_cutoff_trials (o : ℍ) (a E : ℝ≥0∞) :
    letI : MeasurableSpace C(ℍ,ℝ) := borel _
    MeasurableSet (openingCutoffTrials (R:=R) o a E) := by
  let : MeasurableSpace C(ℍ,ℝ) := borel _
  let : BorelSpace C(ℍ,ℝ) := ⟨rfl⟩
  have hV : MeasurableSet (openingTrialValues (R:=R)) :=
    isClosed_opening_trial_values.measurableSet
  have hL : MeasurableSet {p : OpeningRepresentation R × C(ℍ,ℝ) |
      LocallyLipschitzOn upperPlane (openingTrialPlaneLift p.2)} :=
    isBorel_opening_trial_local_lipschitz.preimage measurable_snd
  exact hV.inter (hL.inter (measurableSet_opening_full_plateau.inter
    ((measurableSet_le (measurable_opening_trial_area o) measurable_const).inter
      (measurableSet_le (measurable_opening_trial_energy o) measurable_const))))

/-- The fixed-length trial graph is the pullback of the same holonomy
graph, so its tests agree with those on the original total length face. -/
def markedOpeningCutoffTrials (o : ℍ) (a E : ℝ≥0∞) : Set (MarkedRepresentation P L × C(ℍ,ℝ)) :=
  (fun p => (openingRepresentationOfMarked p.1,p.2)) ⁻¹' openingCutoffTrials o a E

theorem measurableSet_marked_opening_cutoff_trials (o : ℍ) (a E : ℝ≥0∞) :
    letI : MeasurableSpace C(ℍ,ℝ) := borel _
    MeasurableSet (markedOpeningCutoffTrials (P:=P) (L:=L) o a E) :=
  (measurableSet_opening_cutoff_trials o a E).preimage
    ((continuous_opening_representation_of_marked.measurable.comp measurable_fst).prodMk measurable_snd)

/-- Exact projection of the trial graph onto the physical cutoff predicate
for any given coherent lift of this very same group. -/
theorem has_opening_cutoff_iff_marked_trial_exists (ρ : MarkedRepresentation P L)
    (l : SL2Lift (Deck (markedImage ρ))) (o : ℍ) (a E : ℝ≥0∞) :
    letI := lift_discrete (Deck (markedImage ρ)) l
    letI := lift_free (Deck (markedImage ρ)) l
    HasOpeningCutoff l.group (OrbitSurface.projection l.group '' CoreCover.coreDomain ρ.val.hom.range) a E ↔
      ∃ f : C(ℍ,ℝ), (ρ,f) ∈ markedOpeningCutoffTrials o a E := by
  let := lift_discrete (Deck (markedImage ρ)) l
  let := lift_free (Deck (markedImage ρ)) l
  let π : C(ℍ,OrbitSurface l.group) :=
    ⟨OrbitSurface.projection l.group,OrbitSurface.continuous_projection l.group⟩
  constructor
  · rintro ⟨φ,hφ,hLip,hRange,hPlateau,hArea,hEnergy⟩
    let ψ : C(OrbitSurface l.group,ℝ) := ⟨φ,hφ⟩
    let f := ψ.comp π
    refine ⟨f,?_,?_,?_,?_,?_⟩
    · exact (marked_opening_trial_values_readout ρ f l).mpr ⟨ψ,fun _ => rfl,hRange⟩
    · change LocallyLipschitzOn upperPlane (openingTrialPlaneLift (ψ.comp π))
      rwa [opening_trial_plane_lift_eq]
    · exact (marked_opening_full_plateau_readout ρ l ψ).mpr hPlateau
    · change markedOpeningTrialArea o (ρ,f) ≤ a
      rw [show f = ψ.comp π from rfl,marked_opening_trial_area_readout ρ l o ψ]
      exact hArea
    · change markedOpeningTrialEnergy o (ρ,f) ≤ E
      rw [show f = ⟨φ ∘ OrbitSurface.projection l.group,
          hφ.comp (OrbitSurface.continuous_projection l.group)⟩ from rfl,
        marked_opening_trial_energy_readout ρ l o φ hφ hLip]
      exact hEnergy
  · rintro ⟨f,hValues,hLip,hPlateau,hArea,hEnergy⟩
    obtain ⟨ψ,hψ,hRange⟩ := (marked_opening_trial_values_readout ρ f l).mp hValues
    have hEq : ψ.comp π = f := ContinuousMap.ext hψ
    have hLip' : LocallyLipschitzOn upperPlane (originalRealLift l.group ψ) := by
      rw [← opening_trial_plane_lift_eq l.group ψ,hEq]
      exact hLip
    refine ⟨ψ,ψ.continuous,hLip',hRange,?_,?_,?_⟩
    · apply (marked_opening_full_plateau_readout ρ l ψ).mp
      change frontier (CoreCover.coreDomain ρ.val.hom.range) ⊆
        interior {z | (ψ.comp π) z = 1}
      rwa [hEq]
    · rwa [← marked_opening_trial_area_readout ρ l o ψ,show ψ.comp _ = f from hEq]
    · rw [← marked_opening_trial_energy_readout ρ l o ψ ψ.continuous hLip']
      change markedOpeningTrialEnergy o (ρ,ψ.comp π) ≤ E
      rwa [hEq]

/-- The cutoff screen intrinsic to that represented surface is the same
positive trial projection. Only the ordinary coherent Fuchsian lift
existence is used to select a lift in this statement. -/
theorem has_actual_core_opening_cutoff_iff_marked_trial_exists (ρ : MarkedRepresentation P L)
    (o : ℍ) (a E : ℝ≥0∞) :
    HasActualCoreOpeningCutoff (markedImage ρ) a E ↔
      ∃ f : C(ℍ,ℝ), (ρ,f) ∈ markedOpeningCutoffTrials o a E := by
  let l := classicalLift (Deck (markedImage ρ)) (markedImage ρ).property.2
  constructor
  · intro h
    exact (has_opening_cutoff_iff_marked_trial_exists ρ l o a E).mp (h l)
  · intro h z
    exact (has_opening_cutoff_iff_marked_trial_exists ρ z o a E).mpr h


/-- A measurable coding by genuine positive representations has an
analytic success event in its own Polish coding space. No selection of
trials is required. -/
theorem analyticSet_actual_opening_cutoff_of_measurable_coding
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (ρ : X → MarkedRepresentation P L) (hρ : Measurable ρ) (o : ℍ) (a E : ℝ≥0∞) :
    AnalyticSet {x | HasActualCoreOpeningCutoff (markedImage (ρ x)) a E} := by
  let : MeasurableSpace C(ℍ,ℝ) := borel _
  let : BorelSpace C(ℍ,ℝ) := ⟨rfl⟩
  let T : Set (X × C(ℍ,ℝ)) := (fun p => (ρ p.1,p.2)) ⁻¹' markedOpeningCutoffTrials o a E
  have hT : MeasurableSet T := (measurableSet_marked_opening_cutoff_trials o a E).preimage
    ((hρ.comp measurable_fst).prodMk measurable_snd)
  have hImage : Prod.fst '' T = {x | HasActualCoreOpeningCutoff (markedImage (ρ x)) a E} := by
    ext x
    simp only [mem_ofPred_eq]
    rw [has_actual_core_opening_cutoff_iff_marked_trial_exists (ρ x) o a E]
    constructor
    · rintro ⟨⟨y,f⟩,hf,rfl⟩
      exact ⟨f,hf⟩
    · rintro ⟨f,hf⟩
      exact ⟨(x,f),hf,rfl⟩
  rw [←hImage]
  exact hT.analyticSet.image_of_continuousOn continuous_fst.continuousOn

/-- The actual failure set has a measurable majorant of exactly its mass
under the registered Choquet completion input for the same coded law. -/
theorem actual_opening_cutoff_borel_rejection_of_measurable_coding
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (ρ : X → MarkedRepresentation P L) (hρ : Measurable ρ) (o : ℍ) (a E : ℝ≥0∞)
    (μ : Measure X) (hChoquet : ∀ B : Set X, AnalyticSet B → NullMeasurableSet B μ) :
    let bad := {x | ¬HasActualCoreOpeningCutoff (markedImage (ρ x)) a E}
    ∃ B : Set X, MeasurableSet B ∧ bad ⊆ B ∧ B =ᵐ[μ] bad ∧ μ B = μ bad := by
  intro bad
  have hNull : NullMeasurableSet bad μ :=
    (hChoquet _ (analyticSet_actual_opening_cutoff_of_measurable_coding ρ hρ o a E)).compl
  exact ⟨toMeasurable μ bad,measurableSet_toMeasurable _ _,subset_toMeasurable _ _,
    hNull.toMeasurable_ae_eq,measure_toMeasurable _⟩

end WP.V5.CuspOpening
