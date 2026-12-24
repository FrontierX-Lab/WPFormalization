import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinGraftTuple

/-! Only simultaneous unweighted events on a single all-cusp space remain to compare. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open WP.External WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open MeasureTheory Filter Set Function
open scoped ENNReal UpperHalfPlane

namespace Graft

open Sweep Cutting WP.Analysis.DifferentialPolynomials

variable {g n : ℕ} (hg : 3 ≤ g) (hn : 0 < n) (q : List (Fin n × ℝ))
    (hr : rectangle q) (hd : (q.map Prod.fst).Nodup)

local notation "S₀" => root hg (n + q.length)

theorem simultaneous_iff :
    ∃ W : Set (List (S₀).Words), (∀ z ∈ W, Nested (S₀) z) ∧
      ∀ y : (S₀).X, (S₀).proj y ∈ simultaneous hg hn q hr hd ↔
        ∃ z ∈ W, fits (lengths y) z (q.map Prod.snd) := by
  have hc := (chosen_spec hg hn q hr hd).1
  obtain ⟨W,hW,hw⟩ := flatten hc
  exact ⟨W,hW,fun y => (on_proj (regular hc).1 y).trans (hw _)⟩

theorem eliminate :
    eventTree hg q 0 (fun _ => le_rfl) = ((S₀).ν (simultaneous hg hn q hr hd)).toReal :=
  (actual_rectangle hg hn q hr 0 (fun _ => le_rfl)).trans (joint_mass hg hn q hr hd).symm

def CuspTests : Prop :=
  ∀ (g n : ℕ) (hg : 3 ≤ g) (hn : 0 < n) (q : List (Fin n × ℝ)), 0 < q.length →
    2 * n + q.length ≤ 3 * g - 3 → ∀ (hd : (q.map Prod.fst).Nodup) (hr : rectangle q),
    ((root hg (n + q.length)).ν (simultaneous hg hn q hr hd)).toReal =
      boxIntegral (boundaryValue g n) q 0

theorem cusp_iff : Descendant.PrimitiveBoundary ↔ CuspTests := by
  rw [rectangle_iff]
  constructor
  · intro h g n hg hn q hp hs hd hr
    exact (eliminate hg hn q hr hd).symm.trans (h g n hg hn q hp hs hd hr)
  intro h g n hg hn q hp hs hd hr
  exact (eliminate hg hn q hr hd).trans (h g n hg hn q hp hs hd hr)

theorem higher_cusp_iff : HigherBoundary ↔ CuspTests :=
  actual_boundary_from_three.symm.trans cusp_iff

end Graft

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
