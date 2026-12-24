import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointMomentCDF
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPairUniform

/-! The joint moment law of fixed disjoint pairs, with independent length thresholds. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open MeasureTheory Filter Set Function
open Graft PairList Sweep Physical.Surgery Physical.Weak
open Cutting WP.Analysis.DifferentialPolynomials

variable {g n m : ℕ} (hg : 3 ≤ g) (hn : 0 < n)
local notation "S₀" => root hg (n + m)

include hn in
private theorem labelled_thresholds (q : List (Fin n × ℝ))
    (hr : rectangle q) (hd : (q.map Prod.fst).Nodup) (he : q.length = m)
    (A : Pairs (S₀) m) (z : Fin m → ℝ)
    (hz : ∀ i, (q.get i).2 ^ 2 / 2 = z (i.cast he)) :
    ((S₀).ν {x | ∀ i, pairMoment (A (i,false)).val (A (i,true)).val x < z i}).toReal =
      boxIntegral (labelMass g n) q 0 := by
  subst m
  let e := finCongr (List.length_map (f := Prod.snd) (as := q))
  let B := (e.prodCongr (Equiv.refl Bool)).toEmbedding.trans A
  rw [← prescribed_mass hg hn q hr hd B]
  congr 2
  ext x
  change (∀ i, pairMoment (A (i,false)).val (A (i,true)).val x < z i) ↔
    ∀ i, pairMoment (A (e i,false)).val (A (e i,true)).val x <
      ((q.map Prod.snd).get i) ^ 2 / 2
  rw [← e.forall_congr_right]
  refine forall_congr' fun i => ?_
  rw [List.get_eq_getElem, List.getElem_map]
  rw [show z (e i) = (q.get (e i)).2 ^ 2 / 2 from (hz (e i)).symm]
  rfl

include hn in
theorem joint_thresholds (p : Fin m ↪ Fin n) (A : Pairs (S₀) m) {z : Fin m → ℝ}
    (hz : ∀ i, 0 < z i) (hl : ∀ i, Real.sqrt (2 * z i) ≤ 1 / 2)
    (hb : ∀ i, Real.sqrt (2 * z i) ≤ ShortExit.bound) :
    ((S₀).ν {x | ∀ i, pairMoment (A (i,false)).val (A (i,true)).val x < z i}).toReal =
      boxIntegral (labelMass g n) (List.ofFn fun i => (p i, Real.sqrt (2 * z i))) 0 := by
  refine labelled_thresholds hg hn _ ?_ ?_ List.length_ofFn A z ?_
  · rw [rectangle,List.forall_mem_ofFn_iff]
    intro i
    exact ⟨Real.sqrt_pos.mpr (mul_pos (by norm_num) (hz i)), hl i, hb i⟩
  · rw [List.map_ofFn]
    exact List.nodup_ofFn_ofInjective p.injective
  · intro i
    rw [List.get_ofFn, Real.sq_sqrt (mul_nonneg (by norm_num) (hz _).le)]
    ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
