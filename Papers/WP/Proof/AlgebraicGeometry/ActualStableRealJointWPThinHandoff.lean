import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinLabelPerm

/-! Identify every child normalization with the mass of the next physical parent. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Filter MeasureTheory Set
open scoped _root_.Topology

variable {g n : ℕ}
local notation "V" => WP.boundaryVolumeModel topologicalPsiTheory
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN
open scoped ENNReal

namespace Sweep

variable (hg : 3 ≤ g) (i : Fin n)

include hg in
theorem terminal {L : Fin n → ℝ} (hL : ∀ j, 0 ≤ L j) {x : ℝ} (hx : 0 ≤ x) :
    child g (rest L i 0) x = labelMass g n (Function.update L i x) := by
  have hp := child_perm L i 0 x
  rw [padded,List.replicate_zero,List.append_nil] at hp
  unfold labelMass
  rw [Numerical.volume topologicalPsiTheory (Nat.zero_lt_of_lt i.isLt)
    (show Stable g n by unfold Stable; omega) _ (update_nonneg hL i hx)]
  exact reindex (M := Function.update L i x) (L := (x :: rest L i 0).get)
    (by rw [List.ofFn_get]; exact hp.symm)

theorem next_source {L : Fin n → ℝ} (hL : ∀ j, 0 ≤ L j) {x : ℝ} (hx : 0 ≤ x)
    (k : ℕ) {j : Fin n} (hj : j ≠ i) (hz : L j = 0) :
    child g (rest L i (k+1)) x =
      ((source hg (rest (Function.update L i x) j k)
        (rest_nonneg (update_nonneg hL i hx) _ _)).ν univ).toReal := by
  have he : Function.update L i x j = 0 := (Function.update_of_ne hj _ _).trans hz
  have hp := (child_perm L i (k+1) x).symm.trans (source_perm k he)
  rw [Fixed.measure_volume]
  let S := source hg (rest (Function.update L i x) j k)
    (rest_nonneg (update_nonneg hL i hx) _ _)
  rw [Numerical.volume topologicalPsiTheory
    (show 0 < S.n from Nat.succ_pos _) S.hs S.L S.hp]
  exact reindex (L := (x :: rest L i (k+1)).get)
    (M := (0 :: 0 :: rest (Function.update L i x) j k).get)
    (by rw [List.ofFn_get,List.ofFn_get]; exact hp)

theorem terminal_weight {x : ℝ} (hx : 0 ≤ x) : weight hg i [] x = 1 := by
  have he := terminal hg i (L := 0) (fun _ => le_rfl) hx
  have hp := (child_mass hg _ (rest_nonneg (L := 0) (fun _ => le_rfl) i 0) hx).1
  rw [weight,nextMass,dite_eq_left hx,tree,List.length_nil,← he,div_self hp.ne',
    ENNReal.ofReal_one]

end Sweep

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
