import Papers.WP.Proof.Local.BorderedWP.Representations

/-! Actual formal boundary circles live in the subgroup's OWN complete
quotient, not in the original ambient quotient where two circles may coincide.
This normal geometric record supplies no instance, count bound or statistic. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace WP.V5.Local.CoreMarking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier

/-- Literal boundary-point space of the actual convex core. -/
abbrev CoreBoundary (Gamma : SurfaceGroup) :=
  ↥(projection Gamma '' _root_.frontier (CoreCover.coreDomain Gamma.val.group))

def boundaryPoint (Gamma : SurfaceGroup) (r : PSLAxis Gamma)
    (hfr : range r.axis ⊆ _root_.frontier (CoreCover.coreDomain Gamma.val.group)) : CoreBoundary Gamma :=
  ⟨projection Gamma (r.axis 0),r.axis 0,hfr ⟨0,rfl⟩,rfl⟩

/-- A genuine actual boundary system: every label is a primitive physical
axis on the actual frontier, and labels biject exactly with ALL actual formal
boundary components. The exact trace law fixes each component geometrically. -/
structure BoundarySystem (Gamma : SurfaceGroup) (k : ℕ) where
  axis : Fin k → PSLAxis Gamma
  frontier : ∀ i, range (axis i).axis ⊆ _root_.frontier (CoreCover.coreDomain Gamma.val.group)
  components : Function.Bijective (fun i => ConnectedComponents.mk (boundaryPoint Gamma (axis i) (frontier i)))
  trace_component : ∀ (i : Fin k) (p : CoreBoundary Gamma),
    p.val ∈ pslAxisTrace Gamma (axis i) ↔
      ConnectedComponents.mk p = ConnectedComponents.mk (boundaryPoint Gamma (axis i) (frontier i))

namespace BoundarySystem
variable {Gamma : SurfaceGroup} {k : ℕ} (B : BoundarySystem Gamma k)

def componentIndex : Fin k ≃ ConnectedComponents (CoreBoundary Gamma) :=
  Equiv.ofBijective _ B.components

def lengths : Fin k → ℝ := fun i => (B.axis i).period

lemma lengths_pos (i : Fin k) : 0 < B.lengths i := (B.axis i).period_pos

lemma axisSet_frontier (i : Fin k) : axisSet (B.axis i).deck ⊆ _root_.frontier (CoreCover.coreDomain Gamma.val.group) := by
  rw [axisSet_eq_range _ (B.axis i).axis (B.axis i).isometry _ (B.axis i).period_pos (B.axis i).translates]
  exact B.frontier i

/-- Every point of every actual core boundary circle lies on its selected
primitive geodesic. Distinct ambient boundary shadows are never deduplicated. -/
lemma trace_cover (p : CoreBoundary Gamma) : ∃ i, p.val ∈ pslAxisTrace Gamma (B.axis i) := by
  obtain ⟨i,hi⟩ := B.components.surjective (ConnectedComponents.mk p)
  exact ⟨i,(B.trace_component i p).mpr hi.symm⟩

end BoundarySystem
end WP.V5.Local.CoreMarking
