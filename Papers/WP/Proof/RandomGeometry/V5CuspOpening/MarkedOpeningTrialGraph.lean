import Papers.WP.Proof.RandomGeometry.V5CuspOpening.MarkedOpeningTrialEnergy

/-! Local Lipschitz regularity and exact deck invariance of the actual
positive trial are Borel conditions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

open Set MeasureTheory Topology
open scoped Classical UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.CuspOpening

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel
open WP.V5.Spectral.PlanarCutoffs (originalRealLift)

/-- Extend the continuous lift by zero off the half-plane. Only its
restriction to the open half-plane is used in the trial condition. -/
def openingTrialPlaneLift (f : C(ℍ,ℝ)) (p : Plane) : ℝ :=
  if hp : p ∈ upperPlane then f ⟨⟨p.1,p.2⟩,hp⟩ else 0

private def trialCoordinateBox (m : ℕ) : Set Plane :=
  Icc (-((m:ℝ)+1),1/((m:ℝ)+1)) ((m:ℝ)+1,(m:ℝ)+1)

private theorem trial_coordinate_box_subset_upper (m : ℕ) :
    trialCoordinateBox m ⊆ upperPlane := by
  intro p hp
  exact (by positivity : 0 < 1 / ((m:ℝ)+1)).trans_le hp.1.2

private theorem trial_coordinate_box_neighborhood (p : Plane) (hp : p ∈ upperPlane) :
    ∃ m : ℕ, trialCoordinateBox m ∈ nhds p := by
  have hY : 0 < p.2 := hp
  obtain ⟨m,hm⟩ := exists_nat_gt (max |p.1| (max p.2 (1/p.2)))
  have hx : |p.1| < (m:ℝ)+1 := (lt_of_le_of_lt (le_max_left _ _) hm).trans (by linarith)
  have hy : p.2 < (m:ℝ)+1 :=
    (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hm).trans (by linarith)
  have hz : 1/p.2 < (m:ℝ)+1 :=
    (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hm).trans (by linarith)
  have hq : 1/((m:ℝ)+1) < p.2 := by
    exact (one_div_lt_one_div_of_lt (one_div_pos.mpr hY) hz).trans_eq (one_div_one_div _)
  let V : Set Plane := Ioo (-((m:ℝ)+1)) ((m:ℝ)+1) ×ˢ Ioo (1/((m:ℝ)+1)) ((m:ℝ)+1)
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  have hMem : p ∈ V := ⟨abs_lt.mp hx,⟨hq,hy⟩⟩
  exact ⟨m,Filter.mem_of_superset (hV.mem_nhds hMem) (fun q hq' =>
    ⟨⟨hq'.1.1.le,hq'.2.1.le⟩,⟨hq'.1.2.le,hq'.2.2.le⟩⟩)⟩

private theorem opening_trial_local_lipschitz_iff (f : C(ℍ,ℝ)) :
    LocallyLipschitzOn upperPlane (openingTrialPlaneLift f) ↔ ∀ m : ℕ, ∃ N : ℕ,
      LipschitzOnWith (N : NNReal) (openingTrialPlaneLift f) (trialCoordinateBox m) := by
  constructor
  · intro h m
    obtain ⟨K,hK⟩ := (h.mono (trial_coordinate_box_subset_upper m)).exists_lipschitzOnWith_of_compact
      (show IsCompact (trialCoordinateBox m) from isCompact_Icc)
    exact ⟨⌈K⌉₊,hK.weaken (Nat.le_ceil K)⟩
  · intro h p hp
    obtain ⟨m,hm⟩ := trial_coordinate_box_neighborhood p hp
    obtain ⟨N,hN⟩ := h m
    exact ⟨N,trialCoordinateBox m,mem_nhdsWithin_of_mem_nhds hm,hN⟩

/-- The exact local Lipschitz condition on the lift belongs to the
Borel trial graph. The Lipschitz constants may vary with the box. -/
theorem isBorel_opening_trial_local_lipschitz :
    letI : MeasurableSpace C(ℍ,ℝ) := borel _
    MeasurableSet {f : C(ℍ,ℝ) | LocallyLipschitzOn upperPlane (openingTrialPlaneLift f)} := by
  let : MeasurableSpace C(ℍ,ℝ) := borel _
  let : BorelSpace C(ℍ,ℝ) := ⟨rfl⟩
  rw [show {f : C(ℍ,ℝ) | LocallyLipschitzOn upperPlane (openingTrialPlaneLift f)} =
      ⋂ m : ℕ, ⋃ N : ℕ, {f : C(ℍ,ℝ) |
        LipschitzOnWith (N:NNReal) (openingTrialPlaneLift f) (trialCoordinateBox m)} by
    ext f
    simpa only [mem_ofPred_eq,mem_iInter,mem_iUnion] using opening_trial_local_lipschitz_iff f]
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iUnion
  intro N
  apply IsClosed.measurableSet
  let K := trialCoordinateBox m
  let pt (p : K) : ℍ := ⟨⟨p.val.1,p.val.2⟩,trial_coordinate_box_subset_upper m p.property⟩
  rw [show {f : C(ℍ,ℝ) | LipschitzOnWith (N:NNReal) (openingTrialPlaneLift f) K} =
      ⋂ p : K, ⋂ q : K, {f : C(ℍ,ℝ) | dist (f (pt p)) (f (pt q)) ≤ (N:ℝ)*dist p.val q.val} by
    ext f
    simp only [mem_ofPred_eq,mem_iInter,Subtype.forall,pt]
    refine ⟨fun h p hp q hq => ?_,fun h => LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_⟩
    · have h' := h.dist_le_mul p hp q hq
      rwa [openingTrialPlaneLift,dite_eq_left (trial_coordinate_box_subset_upper m hp),
        openingTrialPlaneLift,dite_eq_left (trial_coordinate_box_subset_upper m hq)] at h'
    · rw [openingTrialPlaneLift,dite_eq_left (trial_coordinate_box_subset_upper m hp),
        openingTrialPlaneLift,dite_eq_left (trial_coordinate_box_subset_upper m hq)]
      exact h p hp q hq]
  exact isClosed_iInter (fun p => isClosed_iInter fun q =>
    isClosed_le ((continuous_eval_const (pt p)).dist (continuous_eval_const (pt q))) continuous_const)


variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

/-- These continuous lifts have unit-interval range and descend to the
actual positive marked representation. Both conditions are closed in the
product topology with the compact-open topology on the lifts. -/
def openingTrialValues : Set (OpeningRepresentation R × C(ℍ,ℝ)) :=
  {p | (∀ w : Deck R.val, ∀ z : ℍ, p.2 (p.1.val.hom w • z) = p.2 z) ∧
    ∀ z : ℍ, p.2 z ∈ Icc (0:ℝ) 1}

theorem isClosed_opening_trial_values :
    IsClosed (openingTrialValues (R:=R)) := by
  let X := OpeningRepresentation R × C(ℍ,ℝ)
  rw [show openingTrialValues (R:=R) =
    (⋂ w : Deck R.val, ⋂ z : ℍ, {p : X | p.2 (p.1.val.hom w • z) = p.2 z}) ∩
    (⋂ z : ℍ, {p : X | p.2 z ∈ Icc (0:ℝ) 1}) by
    ext p
    simp only [openingTrialValues,mem_ofPred_eq,mem_inter_iff,mem_iInter]
    rfl]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro w
    apply isClosed_iInter
    intro z
    have hMove : Continuous (fun p : X => p.1.val.hom w • z) :=
      ((continuous_opening_deck_evaluation w).comp continuous_fst).smul continuous_const
    exact isClosed_eq (continuous_eval.comp (continuous_snd.prodMk hMove))
      ((continuous_eval_const z).comp continuous_snd)
  · exact isClosed_iInter (fun z => isClosed_Icc.preimage
      ((continuous_eval_const z).comp continuous_snd))

def markedOpeningTrialValues : Set (MarkedRepresentation P L × C(ℍ,ℝ)) :=
  (fun p => (openingRepresentationOfMarked p.1,p.2)) ⁻¹' openingTrialValues

theorem isClosed_marked_opening_trial_values :
    IsClosed (markedOpeningTrialValues (P:=P) (L:=L)) :=
  isClosed_opening_trial_values.preimage
    ((continuous_opening_representation_of_marked.comp continuous_fst).prodMk continuous_snd)

/-- Membership is exactly descent to a continuous trial of unit-interval
range on the very same quotient of any coherent lift. -/
theorem marked_opening_trial_values_readout
    (ρ : MarkedRepresentation P L) (f : C(ℍ,ℝ))
    (l : SL2Lift (Deck (markedImage ρ))) :
    (ρ,f) ∈ markedOpeningTrialValues ↔
      ∃ φ : C(OrbitSurface l.group,ℝ), (∀ z : ℍ, φ (OrbitSurface.projection l.group z) = f z) ∧
        ∀ q : OrbitSurface l.group, φ q ∈ Icc (0:ℝ) 1 := by
  let π := OrbitSurface.projection l.group
  change ((∀ w : Deck R.val, ∀ z : ℍ, f (ρ.val.hom w • z) = f z) ∧ ∀ z : ℍ, f z ∈ Icc (0:ℝ) 1) ↔ _
  constructor
  · rintro ⟨hInvar,hRange⟩
    have hFactor : Function.FactorsThrough f π := by
      intro z y hy
      obtain ⟨γ,rfl⟩ := (OrbitSurface.projection_eq_iff l.group z y).mp hy
      obtain ⟨w,hw⟩ : ∃ w : Deck R.val, ρ.val.hom w = (l.equivalence γ : PSL2) :=
        (l.equivalence γ).property
      change f z = f ((γ : SL(2,ℝ)) • z)
      simpa only [hw,lift_action _ l γ z] using (hInvar w z).symm
    let φ := (OrbitSurface.isOpenQuotientMap_projection l.group).isQuotientMap.lift
      (f := (⟨π,OrbitSurface.continuous_projection l.group⟩ : C(ℍ,OrbitSurface l.group))) f hFactor
    have hφ (z : ℍ) : φ (π z) = f z := by
      exact congrArg (fun ψ : C(ℍ,ℝ) => ψ z)
        ((OrbitSurface.isOpenQuotientMap_projection l.group).isQuotientMap.lift_comp
          (f := (⟨π,OrbitSurface.continuous_projection l.group⟩ : C(ℍ,OrbitSurface l.group))) f hFactor)
    refine ⟨φ,hφ,?_⟩
    intro q
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective l.group q
    rw [hφ]
    exact hRange z
  · rintro ⟨φ,hφ,hRange⟩
    refine ⟨fun w z => ?_,fun z => hφ z ▸ hRange (π z)⟩
    let k : Deck (markedImage ρ) := ⟨ρ.val.hom w,⟨w,rfl⟩⟩
    let γ := l.equivalence.symm k
    have hMove : ρ.val.hom w • z = (γ : SL(2,ℝ)) • z := by
      have h := lift_action _ l γ z
      change (l.equivalence (l.equivalence.symm k) : PSL2) • z = (γ : SL(2,ℝ)) • z at h
      rw [l.equivalence.apply_symm_apply] at h
      exact h
    rw [←hφ,←hφ,hMove]
    exact congrArg φ (OrbitSurface.projection_smul l.group γ z)

end WP.V5.CuspOpening
