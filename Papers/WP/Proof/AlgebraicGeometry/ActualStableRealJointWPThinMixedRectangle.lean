import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMixedSweep

/-! The small rectangle criterion on all-cusp sources and actual mixed child events. -/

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

theorem root_zero (hg : 3 ≤ g) (i : Fin n) (k : ℕ) :
    (source hg (rest 0 i k) (rest_nonneg (L := 0) (fun _ => le_rfl) i k)).L = 0 := by
  funext j
  have hj := List.get_mem (0 :: 0 :: rest (0 : Fin n → ℝ) i k) j
  have hz (x : ℝ) (hx : x ∈ 0 :: 0 :: rest (0 : Fin n → ℝ) i k) : x = 0 := by
    rw [rest_zero] at hx
    rcases List.mem_cons.mp hx with h|h
    · exact h
    rcases List.mem_cons.mp h with h'|h'
    · exact h'
    exact (List.mem_replicate.mp h').2
  exact hz _ hj

theorem relative_le (hg : 3 ≤ g) (q : List (Fin n × ℝ))
    (hq : rectangle q) (i : Fin n) (hd : (i :: q.map Prod.fst).Nodup)
    (L : Fin n → ℝ) (hL : ∀ j, 0 ≤ L j) (hz : ∀ j ∈ q.map Prod.fst, L j = 0)
    (x : ℝ) (hx : 0 ≤ x) :
    ENNReal.ofReal (eventTree hg q _ (update_nonneg hL i hx) /
      child g (rest L i q.length) x) ≤ 1 := by
  rw [event_eq hg q hq]
  have ht := rest_nonneg hL i q.length
  apply ENNReal.ofReal_le_one.mpr
  apply (div_le_one (child_mass hg _ ht hx).1).mpr
  exact next_le hg q (fun z h => (hq z h).2.2) i hd L hL hz x hx

def RectangleTests : Prop :=
  ∀ (g n : ℕ) (hg : 3 ≤ g), 0 < n → ∀ q : List (Fin n × ℝ), 0 < q.length →
    2 * n + q.length ≤ 3 * g - 3 → (q.map Prod.fst).Nodup → rectangle q →
    eventTree hg q 0 (fun _ => le_rfl) = boxIntegral (boundaryValue g n) q 0

theorem rectangle_iff : Descendant.PrimitiveBoundary ↔ RectangleTests := by
  constructor
  · intro h g n hg hn q _ _ _ hq
    rw [actual_rectangle hg hn q hq]
    exact box_congr (fun L => measured_iff.mpr (primitive_iff.mp h) g n L
      (by unfold Stable; omega)) q (fun z hz => (hq z hz).1) 0 (fun _ => le_rfl)
  intro h
  apply box_iff.mpr
  intro g n hg hn q hp hs hd hq hb hl
  have hr : rectangle q := fun z hz => ⟨hq z hz,(hl z hz).le,(hb z hz).le⟩
  exact (actual_rectangle hg hn q hr 0 (fun _ => le_rfl)).symm.trans
    (h g n hg hn q hp hs hd hr)

theorem higher_rectangle_iff : HigherBoundary ↔ RectangleTests :=
  actual_boundary_from_three.symm.trans rectangle_iff

end Sweep

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
