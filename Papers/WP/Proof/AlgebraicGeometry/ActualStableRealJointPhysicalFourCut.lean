import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalUnweighted

/-! Evaluate all labelled four-point child integrals, including cusps and equal lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory


open Leading Leading.Fixed WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.Joint
open WP.Geometry.HyperbolicGaps.Normal
open scoped ENNReal UpperHalfPlane MatrixGroups
variable {S : Fixed}

open BorderedWP.TraceCoordinates

theorem volumeAt_three (L : List ℝ) (hl : L.length = 3) (hL : ∀ t ∈ L, 0 ≤ t) :
    volumeAt (0,L) = 1 := by
  have h (M : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ M i) :
      actualWPModuliMeasure 0 3 M Set.univ = 1 := by
    have hs : WP.Stable 0 3 := by decide
    let S : Fixed := ⟨0,3,hs,M,hp⟩
    obtain ⟨O⟩ := actualWPStableMeasure_orbifold 0 3 hs M hp
    exact S.measure_volume.symm.trans (actual_pants_orbifold_mass_one_of_labelled_peripherals _ O)
  have hk (n : ℕ) (hn : n = 3) (M : Fin n → ℝ) (hp : ∀ i, 0 ≤ M i) :
      actualWPModuliMeasure 0 n M Set.univ = 1 := by
    subst n
    exact h M hp
  rw [volumeAt,ite_eq_left (show 2 < 2 * 0 + L.length by omega)]
  exact hk _ hl L.get fun i => hL _ (List.get_mem _ i)

theorem four_oneCut_integral (x : ℝ) (L : List ℝ) (j : Fin L.length)
    (hl : L.length = 3) (hL : ∀ t ∈ L, 0 ≤ t) :
    oneCutVolume 0 x L j =
      ∫ t in Set.Ioi (0 : ℝ), t * fourMarkedNormalizedGap x (L.get j) t := by
  apply integral_congr_ae
  filter_upwards [ray_pos] with t ht
  have hc : (t :: L.eraseIdx j.val).length = 3 := by
    rw [List.length_cons,List.length_eraseIdx_of_lt j.isLt]
    omega
  have hp : ∀ s ∈ t :: L.eraseIdx j.val, 0 ≤ s := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl|h
    · exact ht.le
    exact hL _ (List.mem_of_mem_eraseIdx h)
  rw [volumeAt_three _ hc hp,ENNReal.toReal_one,mul_one]

theorem four_oneCut_channel (x : ℝ) (L : List ℝ) (j : Fin L.length)
    (hx : 0 ≤ x) (hl : L.length = 3) (hL : ∀ t ∈ L, 0 ≤ t) :
    oneCutVolume 0 x L j = (fourMarkedChannelMass x (L.get j)).toReal := by
  rw [four_oneCut_integral x L j hl hL,fourMarkedNormalizedGap_firstMoment,
    fourMarkedChannelMass_eq _ _ hx,ENNReal.toReal_ofReal (by positivity)]


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
