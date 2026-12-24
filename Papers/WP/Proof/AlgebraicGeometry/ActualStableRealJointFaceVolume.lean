import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceSqueeze
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ActualPantsPeripheralIsotropy

/-! Physical WP masses at all faces are limits of the positive-length masses. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory Function
open scoped ENNReal Topology UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.GenuineChildCut WP.V5.BoundaryRelabelProposal WP.V5.Stage1.CoherentLift
open Leading

open BorderedWP.TraceCoordinates

theorem pants_mass (L : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ L i) :
    actualWPModuliMeasure 0 3 L univ = 1 := by
  have hs : WP.Stable 0 3 := by decide
  let S : Fixed := ⟨0,3,hs,L,hp⟩
  obtain ⟨O⟩ := actualWPStableMeasure_orbifold 0 3 hs L hp
  exact S.measure_volume.symm.trans (actual_pants_orbifold_mass_one_of_labelled_peripherals _ O)

variable {g n : ℕ} (hs : WP.Stable g n) {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i)

include hs hL

theorem mass_tendsto {u : ℕ → Fin n → ℝ} (hu : ∀ k i, 0 < u k i)
    (ht : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun k => actualWPModuliMeasure g n (u k) univ)
      atTop (𝓝 (actualWPModuliMeasure g n L univ)) := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · have he (k) : u k = L := funext fun i => Fin.elim0 i
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun k => congrArg (fun V =>
      actualWPModuliMeasure g 0 V univ) (he k).symm
  rcases Nat.eq_zero_or_pos (pantsDimension g n) with hd|hd
  · have hs' : 2 < 2*g+n := hs
    unfold pantsDimension at hd
    obtain rfl : g = 0 := by omega
    obtain rfl : n = 3 := by omega
    simp_rw [pants_mass L hL,fun k => pants_mass (u k) (fun i => (hu k i).le)]
    exact tendsto_const_nhds
  have ha : ∃ i, 0 < L i ∨ L = 0 := by
    by_cases h : ∃ i, 0 < L i
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,Or.inl hi⟩
    exact ⟨⟨0,hn⟩,Or.inr (funext fun i => le_antisymm
      (not_lt.mp fun hi => h ⟨i,hi⟩) (hL i))⟩
  obtain ⟨i,hi⟩ := ha
  let S : Fixed := ⟨g,n,hs,L,hL⟩
  let T : Opening S := ⟨u,hu,ht,i,hi,⟨0,hd⟩⟩
  exact T.tendsto_actual

theorem volume_tendsto {u : ℕ → Fin n → ℝ} (hu : ∀ k i, 0 < u k i)
    (ht : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun k => (actualWPModuliMeasure g n (u k) univ).toReal)
      atTop (𝓝 ((actualWPModuliMeasure g n L univ).toReal)) :=
  (ENNReal.tendsto_toReal (actualWPModuliMeasure_finite g n L hs hL)).comp
    (mass_tendsto hs hL hu ht)

theorem volume_extend (F : (Fin n → ℝ) → ℝ) (hf : Continuous F)
    (hpos : ∀ V, (∀ i, 0 < V i) → (actualWPModuliMeasure g n V univ).toReal = F V) :
    (actualWPModuliMeasure g n L univ).toReal = F L := by
  let u (k : ℕ) (i : Fin n) := L i + 1 / ((k : ℝ) + 1)
  have hu (k i) : 0 < u k i := add_pos_of_nonneg_of_pos (hL i) (by positivity)
  have ht : Tendsto u atTop (𝓝 L) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [add_zero] using
      (tendsto_const_nhds (x := L i)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have h := volume_tendsto hs hL hu ht
  simp_rw [fun k => hpos (u k) (hu k)] at h
  exact tendsto_nhds_unique h ((hf.tendsto L).comp ht)


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
