import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.LocallyFinite

noncomputable section
open Set

namespace WP.Topology.FiniteClosedCover

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Finite ι]

def glue (S : ι → Set X) (hS : ∀ i, IsClosed (S i)) (hcover : ⋃ i, S i = univ)
    (φ : ∀ i, C(S i,Y))
    (hφ : ∀ i j (x : X) (hi : x ∈ S i) (hj : x ∈ S j), φ i ⟨x,hi⟩ = φ j ⟨x,hj⟩) :
    C(X,Y) where
  toFun := Set.liftCover S (fun i => φ i) hφ hcover
  continuous_toFun := by
    apply (locallyFinite_of_finite S).continuous hcover hS
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    simpa +unfoldPartialApp only [Set.domRestrict,Set.liftCover_coe] using (φ i).continuous

lemma glue_coe (S : ι → Set X) (hS : ∀ i, IsClosed (S i)) (hcover : ⋃ i, S i = univ)
    (φ : ∀ i, C(S i,Y))
    (hφ : ∀ i j (x : X) (hi : x ∈ S i) (hj : x ∈ S j), φ i ⟨x,hi⟩ = φ j ⟨x,hj⟩)
    (i : ι) (x : S i) : glue S hS hcover φ hφ x = φ i x := by
  change Set.liftCover S (fun i => φ i) hφ hcover x = φ i x
  exact Set.liftCover_coe x

end WP.Topology.FiniteClosedCover
