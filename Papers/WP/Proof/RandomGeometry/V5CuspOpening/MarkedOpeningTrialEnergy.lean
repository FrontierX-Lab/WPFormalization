import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OldWPCutoffEnergy
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningTrialParameters

/-! Joint Borel readout of the entire genuine weak energy of an opened
trial on the actual marked positive surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.CuspOpening

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet
open WP.V5.Spectral.PlanarCutoffs (originalRealLift)
open WP.V5.Stage1.FermiCollar.ClassicalTargets

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

theorem continuous_marked_opening_deck_evaluation (w : Deck R.val) :
    Continuous (fun ρ : MarkedRepresentation P L => ρ.val.hom w) := by
  have hEval : Continuous (fun ρ : Representation R => (ρ.hom : Deck R.val → PSL2)) :=
    continuous_induced_dom
  exact (continuous_apply w).comp (hEval.comp continuous_subtype_val)

local instance markedOpeningDeckFree (ρ : MarkedRepresentation P L) :
    IsCancelSMul (Deck (markedImage ρ)) ℍ :=
  native_free_of_torsionFree (Deck (markedImage ρ)) (markedImage ρ).property.2

/-- The full Dirichlet comparison for the actual group of a positive
marked representation. The reference deck elements enumerate every
element of its image subgroup without choosing any coherent lift. -/
def openingDirichlet (o : ℍ) : Set (OpeningRepresentation R × ℍ) :=
  {q | ∀ w : Deck R.val, dist q.2 o ≤ dist q.2 (q.1.val.hom w • o)}

theorem measurableSet_opening_dirichlet (o : ℍ) :
    MeasurableSet (openingDirichlet (R:=R) o) := by
  let : DiscreteTopology (Deck R.val) := R.val.property.1
  rw [show openingDirichlet (R:=R) o =
      ⋂ w : Deck R.val, {q : OpeningRepresentation R × ℍ |
        dist q.2 o ≤ dist q.2 (q.1.val.hom w • o)} by
    ext q
    simp [openingDirichlet]]
  apply MeasurableSet.iInter
  intro w
  exact measurableSet_le (measurable_snd.dist measurable_const)
    (measurable_snd.dist (((continuous_opening_deck_evaluation w).measurable.comp
      measurable_fst).smul measurable_const))

/-- The very same trial cell on a fixed-length positive representation. -/
def markedOpeningDirichlet (o : ℍ) : Set (MarkedRepresentation P L × ℍ) :=
  (fun p => (openingRepresentationOfMarked p.1,p.2)) ⁻¹' openingDirichlet o

theorem measurableSet_marked_opening_dirichlet (o : ℍ) :
    MeasurableSet (markedOpeningDirichlet (P:=P) (L:=L) o) :=
  (measurableSet_opening_dirichlet o).preimage
    ((continuous_opening_representation_of_marked.measurable.comp measurable_fst).prodMk measurable_snd)

/-- A Dirichlet section is the original geometric cell of any coherent
lift of precisely the same positive marked representation. -/
theorem marked_opening_dirichlet_section (ρ : MarkedRepresentation P L)
    (l : SL2Lift (Deck (markedImage ρ))) (o : ℍ) :
    Prod.mk ρ ⁻¹' markedOpeningDirichlet o = dirichletCell l.group o := by
  ext z
  constructor
  · intro hz δ
    obtain ⟨w,hw⟩ : ∃ w : Deck R.val, ρ.val.hom w = (l.equivalence δ : PSL2) :=
      (l.equivalence δ).property
    have h := hz w
    change dist z o ≤ dist z (ρ.val.hom w • o) at h
    rw [hw,lift_action _ l δ o] at h
    exact h
  · intro hz w
    let k : Deck (markedImage ρ) := ⟨ρ.val.hom w,⟨w,rfl⟩⟩
    let δ := l.equivalence.symm k
    have hAct : ρ.val.hom w • o = (δ : SL(2,ℝ)) • o := by
      have h := lift_action _ l δ o
      change (l.equivalence (l.equivalence.symm k) : PSL2) • o = (δ : SL(2,ℝ)) • o at h
      rw [l.equivalence.apply_symm_apply] at h
      exact h
    change dist z o ≤ dist z (ρ.val.hom w • o)
    rw [hAct]
    exact hz δ

/-- The whole physical Dirichlet integral of the same Borel difference
quotient density used by the original old trial. -/
def openingTrialEnergy (o : ℍ) (p : OpeningRepresentation R × C(ℍ,ℝ)) : ℝ≥0∞ :=
  ∫⁻ z in {z | (p.1,z) ∈ openingDirichlet o}, oldTrialEnergyDensity (p.2,z)

theorem measurable_opening_trial_energy (o : ℍ) :
    letI : MeasurableSpace C(ℍ,ℝ) := borel _
    Measurable (openingTrialEnergy (R:=R) o) := by
  let : MeasurableSpace C(ℍ,ℝ) := borel _
  let S : Set ((OpeningRepresentation R × C(ℍ,ℝ)) × ℍ) :=
    {q | (q.1.1,q.2) ∈ openingDirichlet o}
  have hS : MeasurableSet S := (measurableSet_opening_dirichlet o).preimage
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hD : Measurable (fun q : (OpeningRepresentation R × C(ℍ,ℝ)) × ℍ =>
      oldTrialEnergyDensity (q.1.2,q.2)) :=
    measurable_old_trial_energy_density.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  convert (hD.indicator hS).lintegral_prod_right' (ν := (volume : Measure ℍ)) using 1
  funext p
  exact (lintegral_indicator (measurable_prodMk_left hS) _).symm

/-- Whole weak-test energy on a fixed-length slice of the same trial. -/
def markedOpeningTrialEnergy (o : ℍ) (p : MarkedRepresentation P L × C(ℍ,ℝ)) : ℝ≥0∞ :=
  openingTrialEnergy o (openingRepresentationOfMarked p.1,p.2)

theorem measurable_marked_opening_trial_energy (o : ℍ) :
    letI : MeasurableSpace C(ℍ,ℝ) := borel _
    Measurable (markedOpeningTrialEnergy (P:=P) (L:=L) o) :=
  (measurable_opening_trial_energy o).comp
    ((continuous_opening_representation_of_marked.measurable.comp measurable_fst).prodMk measurable_snd)

/-- This joint Borel energy reads the exact weak energy of a locally
Lipschitz O.2 cutoff on the same complete opened quotient, without a
measurable choice of coherent lift. -/
theorem marked_opening_trial_energy_readout (ρ : MarkedRepresentation P L)
    (l : SL2Lift (Deck (markedImage ρ))) (o : ℍ) :
    letI := lift_discrete (Deck (markedImage ρ)) l
    letI := lift_free (Deck (markedImage ρ)) l
    ∀ (φ : Geometry.HyperbolicModel.OrbitSurface l.group → ℝ) (hφ : Continuous φ),
      LocallyLipschitzOn upperPlane (originalRealLift l.group φ) →
      markedOpeningTrialEnergy o (ρ,⟨φ ∘ OrbitSurface.projection l.group,
        hφ.comp (OrbitSurface.continuous_projection l.group)⟩) =
      weakEnergy l.group (fun q => (φ q:ℂ)) := by
  let := lift_discrete (Deck (markedImage ρ)) l
  let := lift_free (Deck (markedImage ρ)) l
  intro φ hφ hLip
  have hSet : {z | (ρ,z) ∈ markedOpeningDirichlet o} = dirichletCell l.group o :=
    marked_opening_dirichlet_section ρ l o
  change (∫⁻ z in {z | (ρ,z) ∈ markedOpeningDirichlet o},
      oldTrialEnergyDensity (⟨φ ∘ OrbitSurface.projection l.group,
        hφ.comp (OrbitSurface.continuous_projection l.group)⟩,z)) = _
  rw [hSet]
  exact opening_lift_trial_energy_dirichlet l.group o φ hφ hLip

/-- A marked positive lift is constant one on an open displacement
tube about its own peripheral waist. The radius is chosen rationally
so that the quantified condition remains Borel. -/
def markedOpeningTrialPlateau (i : Fin n) : Set (MarkedRepresentation P L × C(ℍ,ℝ)) :=
  {p | ∃ r : ℚ, 0 < r ∧ ∀ z : ℍ,
    dist z (p.1.val.hom (P.generator i) • z) < L i+(r:ℝ) → p.2 z = 1}

theorem measurableSet_marked_opening_trial_plateau (i : Fin n) :
    letI : MeasurableSpace C(ℍ,ℝ) := borel _
    MeasurableSet (markedOpeningTrialPlateau (P:=P) (L:=L) i) := by
  let : MeasurableSpace C(ℍ,ℝ) := borel _
  let : BorelSpace C(ℍ,ℝ) := ⟨rfl⟩
  let X := MarkedRepresentation P L × C(ℍ,ℝ)
  obtain ⟨S,hS,hDense⟩ := TopologicalSpace.exists_countable_dense ℍ
  let : Countable S := hS.to_subtype
  have hSet : markedOpeningTrialPlateau (P:=P) (L:=L) i =
      ⋃ r : {r : ℚ // 0 < r}, ⋂ z : S, {p : X |
        dist z.val (p.1.val.hom (P.generator i) • z.val) < L i+(r.val:ℝ) → p.2 z.val = 1} := by
    ext p
    simp only [markedOpeningTrialPlateau,mem_ofPred_eq,mem_iUnion,mem_iInter]
    constructor
    · rintro ⟨r,hr,h⟩
      exact ⟨⟨r,hr⟩,fun z => h z.val⟩
    · rintro ⟨r,h⟩
      refine ⟨r.val,r.property,?_⟩
      intro z hz
      by_contra hf
      let U : Set ℍ := {w | dist w (p.1.val.hom (P.generator i) • w) < L i+(r.val:ℝ)} ∩
        {w | p.2 w ≠ 1}
      have hU : IsOpen U := (isOpen_lt
        (continuous_id.dist (continuous_const_smul _)) continuous_const).inter
        (isClosed_eq p.2.continuous continuous_const).isOpen_compl
      obtain ⟨w,hw,hwS⟩ := hDense.inter_open_nonempty U hU ⟨z,hz,hf⟩
      exact hw.2 (h ⟨w,hwS⟩ hw.1)
  rw [hSet]
  apply MeasurableSet.iUnion
  intro r
  apply MeasurableSet.iInter
  intro z
  have hMove : Measurable (fun p : X => p.1.val.hom (P.generator i) • z.val) :=
    ((continuous_marked_opening_deck_evaluation (P:=P) (L:=L) (P.generator i)).measurable.comp
      measurable_fst).smul measurable_const
  have hTube : MeasurableSet {p : X |
      dist z.val (p.1.val.hom (P.generator i) • z.val) < L i+(r.val:ℝ)} :=
    measurableSet_lt (measurable_const.dist hMove) measurable_const
  have hValue : MeasurableSet {p : X | p.2 z.val = 1} :=
    measurableSet_eq_fun ((continuous_eval_const z.val).measurable.comp measurable_snd)
      measurable_const
  convert hTube.compl.union hValue using 1
  ext p
  simp only [mem_ofPred_eq,mem_union,mem_compl_iff]
  tauto


end WP.V5.CuspOpening
