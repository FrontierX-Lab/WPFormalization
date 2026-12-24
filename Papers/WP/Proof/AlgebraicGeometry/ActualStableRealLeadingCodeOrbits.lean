import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingSingleSurface
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalMarkingCodes

/-! Every orbit of an actual edge or return stays in the corresponding gap image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements





section Orbits
variable {S : Fixed} (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (ρ : S.Reps) {p : S.Words}

theorem edge_orbit (hp : p ∈ range (census hS hd i ρ).edgeCode) :
    MulAction.orbit S.G p ⊆ range (census hS hd i ρ).edgeCode := by
  rintro _ ⟨u,rfl⟩
  obtain ⟨φ,rfl,hφ⟩ := OrderTrace.marked_root S.M i u
  let τ : S.Reps := ⟨_,S.act.admissible φ⁻¹ ρ⟩
  exact (census hS hd i ρ).edge_mark (census hS hd i τ) S.F S.M φ (fun _ => rfl) hφ hp

theorem bend_orbit (hp : p ∈ range (census hS hd i ρ).bendCode) :
    MulAction.orbit S.G p ⊆ range (census hS hd i ρ).bendCode := by
  rintro _ ⟨u,rfl⟩
  obtain ⟨φ,rfl,hφ⟩ := OrderTrace.marked_root S.M i u
  let τ : S.Reps := ⟨_,S.act.admissible φ⁻¹ ρ⟩
  exact (census hS hd i ρ).bend_mark (census hS hd i τ) S.F S.M φ (fun _ => rfl) hφ hp

end Orbits

namespace Occupation
variable {S : Fixed} {E : Type} [MeasurableSpace E] {μ : Measure E} {D : E → Description}
    (A : Occupation S μ D) (w : S.Words) (K : Set S.Words)

def represented : Prop := match A with
  | .chart _ => w ∈ K
  | .empty _ => True

theorem members_subset (h : ∀ {p}, p ∈ K → MulAction.orbit S.G p ⊆ K)
    (hw : A.represented w K) : A.members w ⊆ K := by
  cases A with
  | chart _ => exact h hw
  | empty _ => exact empty_subset _

end Occupation

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
