import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinJointBox

/-! The original statement on the all-cusp first event with actual FN child orbits. -/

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

def EventTests : Prop :=
  ∀ (g n : ℕ) (hg : 3 ≤ g) (i : Fin n) (q : List (Fin n × ℝ)),
    2 * n + (q.length + 1) ≤ 3 * g - 3 → (i :: q.map Prod.fst).Nodup → radii q →
    (∀ z ∈ q, z.2 < ShortExit.bound) → (∀ z ∈ q, z.2 < 1 / 2) →
    ∀ R : ℝ, 0 < R → R < 1 / 2 → R < ShortExit.bound →
    cuspEvent hg i q R = boxIntegral (boundaryValue g n) ((i,R)::q) 0

theorem event_iff : Descendant.PrimitiveBoundary ↔ EventTests := by
  rw [box_iff]
  constructor
  · intro h g n hg i q hs hd hp hb hl R hR h₁ h₂
    rw [event_box hg i q hp hR h₁.le h₂.le]
    exact h g n hg (Nat.zero_lt_of_lt i.isLt) _ (Nat.succ_pos _) hs hd
      (List.forall_mem_cons.mpr ⟨hR,hp⟩) (List.forall_mem_cons.mpr ⟨h₂,hb⟩)
      (List.forall_mem_cons.mpr ⟨h₁,hl⟩)
  intro h g n hg _ q hn hs hd hp hb hl
  match q with
  | [] => simp at hn
  | (i,R)::q =>
    have hR : 0 < R := hp _ (.head _)
    have h₁ : R < 1 / 2 := hl _ (.head _)
    have h₂ : R < ShortExit.bound := hb _ (.head _)
    have hq : radii q := fun p hx => hp p (.tail _ hx)
    rw [← event_box hg i q hq hR h₁.le h₂.le]
    exact h g n hg i q hs hd hq (fun z hz => hb z (.tail _ hz))
      (fun z hz => hl z (.tail _ hz)) R hR h₁ h₂

theorem higher_event_iff : HigherBoundary ↔ EventTests :=
  actual_boundary_from_three.symm.trans event_iff

end Sweep

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
