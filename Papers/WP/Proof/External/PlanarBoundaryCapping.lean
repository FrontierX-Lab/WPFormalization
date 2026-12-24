import Papers.WP.Proof.Topology.StandardOrientableGenus

/-! Exact scope of the ordinary partial capping statement for a compact
standard planar bordered surface. -/

noncomputable section
set_option autoImplicit false
open Set Topology

namespace WP.Topology.StandardOrientable

/-- Partial capping for the fixed ordinary genus-zero standard model.
The core has one retained boundary and the disks fill its other circles.
All inclusions and attached disks have the inherited Hausdorff topology. -/
def PlanarBoundaryCapping : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    (K : Set X) (B : Set K) (ι : Type) [Finite ι],
    IsCompact K → Nonempty (PairModel K B 0 (1 + Nat.card ι)) →
    ∀ (lab : ConnectedComponents B ≃ Unit ⊕ ι)
      (D : ι → {v : ℂ // ‖v‖ ≤ 1} → X),
      (∀ i, IsClosedEmbedding (D i)) →
      Pairwise (fun i j => Disjoint (range (D i)) (range (D j))) →
      (∀ i, K ∩ range (D i) = D i '' {v | ‖v.val‖ = 1}) →
      (∀ i, K ∩ range (D i) = (fun p : B => p.val.val) ''
        {p | lab (ConnectedComponents.mk p) = Sum.inr i}) →
      Nonempty ((K ∪ ⋃ i, range (D i) : Set X) ≃ₜ {v : ℂ // ‖v‖ ≤ 1})

end WP.Topology.StandardOrientable
