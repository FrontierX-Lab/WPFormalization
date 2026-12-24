import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceBounds

/-! An explicit cuff bound uniform over compact sets of positive lengths. -/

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

open WP.V5.Local.MarkedReference WP.V5.Local.CutTree WP.V5.Stage1.DisjointCarriers
open WP.V5.Local.WordMinimum WP.V5.Local.CoreEndsDictionary WP.External.HyperbolicPacking
open WP.V5.Local.CoreMarking (physicalLength_conjugate physicalLength_inv)

variable {g n : ℕ}

def cap (g n : ℕ) (C : ℝ) :=
  (8 : ℝ)^(4 * (2*g+n-2)) * (2 * (2 * Real.pi * (2 * (g : ℝ) + (n : ℝ) - 2)) + C)

theorem positive_cut {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    (E : ReferencePants R P g) (hn : 0 < n)
    {L : Fin n → ℝ} (hL : ∀ i, 0 < L i) {C : ℝ} (hc : ∑ i, L i ≤ C)
    (ρ : BorderedWP.MarkedRepresentation P L) :
    ∃ b : Fin (pantsDimension g n) → PSLAxis R.val, IsSimpleCut R.val b ∧
      ∀ i, physicalLength (ρ.val.hom (b i).deck) ≤ cap g n C := by
  obtain ⟨k,hk⟩ : ∃ k, 0 + k = n := ⟨n,Nat.zero_add n⟩
  subst n
  let e : Fin k ≃ Fin (0 + k) := finCongr (Nat.zero_add _).symm
  let t : PositiveLengths k := ⟨L ∘ e,fun j => hL (e j)⟩
  have he : Fin.append (fun _ : Fin 0 => 0) t.val = L := by
    funext j
    refine Fin.addCases (fun i => Fin.elim0 i) (fun i => ?_) j
    rw [Fin.append_right]
    exact congrArg L (Fin.ext (by simp [e]))
  let s : BorderedWP.MarkedRepresentation P (Fin.append (fun _ : Fin 0 => 0) t.val) :=
    ⟨ρ.val,he.symm ▸ ρ.property⟩
  obtain ⟨b,hb,hb'⟩ := actual_reference_ordered_mixed_uniform_pants_cut E (by omega) t s
  refine ⟨b,hb,fun i => (hb' i).trans ?_⟩
  unfold cap
  exact mul_le_mul_of_nonneg_left (add_le_add_right ((e.sum_comp L).trans_le hc) _) (by positivity)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
