import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMixedEvent

/-! Compute every sparse box by successive short-pair events in the actual measures. -/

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

def eventTree (hg : 3 ≤ g) :
    List (Fin n × ℝ) → (L : Fin n → ℝ) → (∀ i, 0 ≤ L i) → ℝ
  | [], L, _ => labelMass g n L
  | (i,R)::q, L, hL =>
    let T := rest L i q.length
    let hT := rest_nonneg hL i q.length
    (∫⁻ y in event hg T hT R,
      ENNReal.ofReal (eventTree hg q _
        (update_nonneg hL i (show 0 ≤ observed hg T hT y from Real.sqrt_nonneg _))
        / child g T (observed hg T hT y)) ∂(source hg T hT).ν).toReal

def rectangle (q : List (Fin n × ℝ)) :=
  ∀ z ∈ q, 0 < z.2 ∧ z.2 ≤ 1 / 2 ∧ z.2 ≤ ShortExit.bound

theorem event_eq (hg : 3 ≤ g) (q : List (Fin n × ℝ)) (hq : rectangle q)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    eventTree hg q L hL = tree hg q L hL := by
  induction q generalizing L with
  | nil => rfl
  | cons a q ih =>
    obtain ⟨i,R⟩ := a
    have hr : 0 < R ∧ R ≤ 1 / 2 ∧ R ≤ ShortExit.bound := hq _ (.head _)
    rw [eventTree,tree,relativeMass,orbital_event _ _ _ hr.1 hr.2.1 hr.2.2]
    apply congrArg ENNReal.toReal
    apply lintegral_congr
    intro y
    have hp : 0 ≤ observed hg (rest L i q.length) (rest_nonneg hL i _) y :=
      Real.sqrt_nonneg _
    simp only [dite_eq_left hp,ih (fun p h => hq p (.tail _ h))]

theorem actual_rectangle (hg : 3 ≤ g) (hn : 0 < n)
    (q : List (Fin n × ℝ)) (hq : rectangle q) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    eventTree hg q L hL = boxIntegral (labelMass g n) q L :=
  (event_eq hg q hq L hL).trans (tree_actual hg hn q (fun p h => (hq p h).1) L hL)

end Sweep

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
