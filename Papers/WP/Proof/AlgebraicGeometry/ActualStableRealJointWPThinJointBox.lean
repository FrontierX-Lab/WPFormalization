import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinJointChild

/-! Integrate the child orbit tree over the first short-pair event on the all-cusp source. -/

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

variable (hg : 3 ≤ g) (i : Fin n) (q : List (Fin n × ℝ))

def cuspEvent (R : ℝ) :=
  (outer (g := g) (n := n + q.length) (by omega)
    (rootIndex i q.length) R (weight hg i q)).toReal

theorem cusp_tree (hq : radii q) {R : ℝ}
    (hR : 0 < R) (hl : R ≤ 1 / 2) (hb : R ≤ ShortExit.bound) :
    cuspEvent hg i q R = tree hg ((i,R)::q) 0 (fun _ => le_rfl) := by
  rw [cuspEvent,outer_read _ _ hR hl hb _ (weight_meas hg i q hq),tree]
  rw [unfold_orbital]
  swap
  · exact relativeMass_meas _ _ _ (next_meas hg i q hq)
  apply congrArg ENNReal.toReal
  apply lintegral_congr
  intro x
  have he : ShortExit.opened g (n+q.length) x =
      volumeAt (g,x :: rest 0 i q.length) * ENNReal.ofReal x := by
    rw [ShortExit.opened,rest_zero]
  rw [he]
  rfl

theorem event_box (hq : radii q) {R : ℝ}
    (hR : 0 < R) (hl : R ≤ 1 / 2) (hb : R ≤ ShortExit.bound) :
    cuspEvent hg i q R = boxIntegral (labelMass g n) ((i,R)::q) 0 :=
  (cusp_tree hg i q hq hR hl hb).trans
    (tree_actual hg (Nat.zero_lt_of_lt i.isLt) _ (List.forall_mem_cons.mpr ⟨hR,hq⟩) _ _)

end Sweep

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
