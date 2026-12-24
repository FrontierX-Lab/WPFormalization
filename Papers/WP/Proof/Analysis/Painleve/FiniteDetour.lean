import Papers.WP.Proof.Analysis.Painleve.DetourChainCost
import Papers.WP.Proof.Analysis.Painleve.DetourChainAvoidance
import Papers.WP.Proof.Analysis.Painleve.DetourChainLocation

noncomputable section
namespace WP.Analysis.HuYanDetour
open Complex Set
open scoped BigOperators

/-- A fully constructed finite detour around an arbitrary ordered finite family
of equal-radius disks. All endpoint joins, circle labels, global avoidance and
the total cost estimate are conclusions about the actual 2*n+1 pieces. -/
theorem exists_finite_detour (c : ℕ → ℝ) (n : ℕ) (r L : ℝ)
    (hr : 0<r) (hL : 0≤L) (hc : MonotoneOn c (Iio n))
    (hfirst : 0<n → r≤c 0) (hupper : ∀ i<n, c i≤L)
    (hgap : ∀ i, i+1<n → r<c (i+1)-c i) :
    ∃ P : Fin (2*n+1) → Piece,
      (P 0).eval 0=0 ∧ (P (Fin.last (2*n))).eval 1=(chainEnd c n r L : ℝ) ∧
      (∀ k : Fin (2*n), (P k.castSucc).eval 1=(P k.succ).eval 0) ∧
      (∀ k, LocatedPiece c n r L (P k)) ∧
      (∀ k, ∀ t∈Icc (0 : ℝ) 1, ∀ j<n, r≤‖(P k).eval t-(c j : ℂ)‖) ∧
      (∑ k, (P k).cost)≤Real.pi*L := by
  let P : Fin (2*n+1) → Piece := fun k => chainPiece c n r L k
  refine ⟨P,chainPiece_start c n r L,chainPiece_finish c n r L,?_,?_,?_,?_⟩
  · intro k
    exact chainPiece_adjacent hr hc k.2
  · intro k
    exact chainPiece_located hr hL hc hfirst hupper k.2
  · intro k t ht j hj
    exact chainPiece_avoids hr hc hfirst k.2 hj ht
  · have h := chain_total_cost_le hr hL hc hfirst hupper (fun i hi => (hgap i hi).le)
    change (∑ k : Fin (2*n+1), (chainPiece c n r L k).cost)≤Real.pi*L
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (chainPiece c n r L k).cost) (2*n+1)]
    exact h

/-- All pieces in the constructed detour are actual smooth maps, and their
costs are exactly their constant speed, so the energy integration can use the
same finite cost sum without introducing an abstract length functional. -/
theorem finite_detour_piece_kinematics {m : ℕ} (P : Fin m → Piece) :
    ∀ k, ContDiff ℝ ⊤ (P k).eval ∧ ∀ t : ℝ,
      HasDerivAt (P k).eval ((P k).velocity t) t ∧ ‖(P k).velocity t‖=(P k).cost :=
  fun k => ⟨(P k).contDiff,fun t => ⟨(P k).hasDerivAt t,(P k).norm_velocity t⟩⟩

end WP.Analysis.HuYanDetour
