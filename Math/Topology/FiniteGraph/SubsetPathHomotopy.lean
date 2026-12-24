import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section
open Set

namespace WP.Topology.SubsetPathHomotopy
variable {X : Type*} [TopologicalSpace X] {S : Set X} {a b : X}

def liftPath (γ : Path a b) (hγ : range γ ⊆ S) :
    Path (⟨a,hγ ⟨0,γ.source⟩⟩ : S) ⟨b,hγ ⟨1,γ.target⟩⟩ where
  toFun t := ⟨γ t,hγ ⟨t,rfl⟩⟩
  continuous_toFun := γ.continuous.subtype_mk _
  source' := Subtype.ext γ.source
  target' := Subtype.ext γ.target

lemma liftPath_map (γ : Path a b) (hγ : range γ ⊆ S) :
    (liftPath γ hγ).map continuous_subtype_val = γ := by ext; rfl

/-- Paths in an actual simply connected subspace are homotopic in the ambient space. -/
theorem homotopic_of_range_subset [SimplyConnectedSpace S] (γ δ : Path a b)
    (hγ : range γ ⊆ S) (hδ : range δ ⊆ S) : γ.Homotopic δ := by
  have h := (SimplyConnectedSpace.paths_homotopic (liftPath γ hγ) (liftPath δ hδ)).map
    (⟨Subtype.val,continuous_subtype_val⟩ : C(S,X))
  simpa only [liftPath_map] using h

end WP.Topology.SubsetPathHomotopy
