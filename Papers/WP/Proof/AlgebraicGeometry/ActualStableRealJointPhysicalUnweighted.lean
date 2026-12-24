import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalCutVolumes

/-! Normalize the physical length recursion and discard every unstable child. -/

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

def splitVolumeSum (g : ℕ) (x : ℝ) (L : List ℝ) :=
  ∑ k ∈ Finset.range (g + 1), ∑ I ∈ (Finset.range L.length).powerset,
    splitCutVolume g k (fun i => decide (i ∈ I)) x L

def twoCutVolume (g : ℕ) (x : ℝ) (L : List ℝ) :=
  1 / 2 * loopCutVolume g x L + 1 / 2 * splitVolumeSum g x L

def cutVolume (g : ℕ) (x : ℝ) (L : List ℝ) :=
  (∑ j, oneCutVolume g x L j) + twoCutVolume g x L

theorem physicalRaw_scale {g : ℕ} (hg : 0 < g) (x : ℝ) (L : List ℝ) :
    rawPieces g x L = (x :: L).prod * cutVolume g x L := by
  have hc : (∑ j ∈ Finset.range L.length, rawCuff g j x L) =
      (x :: L).prod * ∑ j, oneCutVolume g x L j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => rawCuff g j x L),Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => physicalCuff_scale g x L j
  rw [rawPieces,cutVolume,twoCutVolume,splitVolumeSum,hc,physicalLoop_scale hg,mul_add,
    mul_add (x :: L).prod (1 / 2 * _),← add_assoc,mul_left_comm (1 / 2 : ℝ),
    mul_left_comm (x :: L).prod (1 / 2 : ℝ) (∑ _ ∈ _,_)]
  congr 2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => physicalSplit_scale _ _ _ _ _

theorem unstable_split_vanishes (g k : ℕ) (p : ℕ → Bool) (x : ℝ) (L : List ℝ)
    (hu : 2 * k + ((choose p L).length + 1) ≤ 2 ∨
      2 * (g - k) + ((choose (fun i => !p i) L).length + 1) ≤ 2) :
    splitCutVolume g k p x L = 0 := by
  unfold splitCutVolume
  rcases hu with h|h <;>
    simp [volumeAt, Nat.not_lt.mpr h]

theorem four_twoCut_vanishes (x : ℝ) (L : List ℝ) (hl : L.length = 3) :
    twoCutVolume 0 x L = 0 := by
  have hz : splitVolumeSum 0 x L = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have h := Finset.mem_range.mp hk
    apply Finset.sum_eq_zero
    intro I _
    apply unstable_split_vanishes
    have hc := choose_card (fun i => decide (i ∈ I)) L
    omega
  simp [twoCutVolume,hz,loopCutVolume]


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
