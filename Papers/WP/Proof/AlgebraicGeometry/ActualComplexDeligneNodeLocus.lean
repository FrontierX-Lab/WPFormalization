import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularTransfer
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedOrbitLimit

/-! The node locus is closed in the space of source orbits. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

open SmoothingDensity

namespace Projection

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P) (i : Index Z)
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "p₀" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family (F.onIndex i))))

def nodeLocus : Set Q.Orbits :=
  {v | ∀ j y (hy : y ∈ (Q j).coordinates.domain),
    Q.orbit ⟨j, y, hy⟩ = v → ¬ F.regularPoint j y hy}

theorem mem_nodeLocus {z : Model e} (hz : z ∈ (Q i).coordinates.domain) :
    Q.orbit ⟨i, z, hz⟩ ∈ F.nodeLocus ↔ ¬ F.regularPoint i z hz := by
  refine ⟨fun h => h i z hz rfl,?_⟩
  intro hn j y hy he hp
  obtain ⟨a⟩ := (Q.orbit_eq ⟨i,z,hz⟩ ⟨j,y,hy⟩).mp he.symm
  exact hn (F.regular_transfer i hz hy a hp)

theorem closed_nodeLocus : IsClosed F.nodeLocus := by
  apply isOpen_compl_iff.mp
  apply (Q.orbit_isOpen _).mpr
  intro j
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have h := not_not.mp (mt (F.mem_nodeLocus j z.property).mpr hz)
  filter_upwards [(continuous_subtype_val.tendsto z).eventually
    (F.regular_near j z.property h)] with w hw
  exact fun hn => (F.mem_nodeLocus j w.property).mp hn hw.choose_spec

end Projection
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
