import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFlatFibreMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexOrbitNeighbourhoods

/-! The orbit spaces of the marked atlases separate points. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces

open Moving.FibreIntegral.Relative

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {R : P.Pairs} {i j : Index Y} {x y : Model d}

theorem orbit_singleton_closed (R : P.Pairs) (v : P.Orbits) :
    IsClosed ({v} : Set P.Orbits) := by
  obtain ⟨⟨j,y⟩,rfl⟩ := P.orbit_surjective v
  apply isOpen_compl_iff.mp
  apply (P.orbit_isOpen _).mpr
  intro i
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change P.orbit ⟨i,x⟩ ≠ P.orbit ⟨j,y⟩ at hx
  have hk : ({y.val} : Set (Model d)) ⊆ (P j).coordinates.domain :=
    Set.singleton_subset_iff.mpr y.property
  have h := branches_cover R x.property isCompact_singleton hk
  filter_upwards [(continuous_subtype_val.tendsto x).eventually h] with z hz
  change P.orbit ⟨i,z⟩ ≠ P.orbit ⟨j,y⟩
  intro he
  obtain ⟨a⟩ := (P.orbit_eq _ _).mp he
  let b := toFibre R z.property hk ⟨⟨y.val,Set.mem_singleton _⟩,a⟩
  obtain ⟨c,_⟩ := hz b.val b.property
  obtain ⟨e,_⟩ := exists_iso_of_point x.property (hk c.property.1) c.property.2.1 c.property.2.2
  have h₁ : c.val.1 = y.val := c.property.1
  rw [h₁] at e
  exact hx ((P.orbit_eq _ _).mpr ⟨e⟩)

theorem orbit_hausdorff (R : P.Pairs) : T2Space P.Orbits := by
  apply t2Space_iff_nhds.mpr
  intro u v h
  obtain ⟨K,hK,hc,hs⟩ := closed_neighbourhood R u _
    ((orbit_singleton_closed R v).isOpen_compl.mem_nhds h)
  refine ⟨K,hK,Kᶜ,hc.isOpen_compl.mem_nhds ?_,disjoint_compl_right⟩
  exact fun hv => hs hv (Set.mem_singleton _)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
