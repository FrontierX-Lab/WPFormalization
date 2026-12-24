import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneProjectOrbits

/-! Flat loci on the marked quotient and finite subsets. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces

open Moving.FibreIntegral.Relative

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {R : P.Pairs} {i j : Index Y} {x y : Model d}
    [∀ i, LocallyOfFiniteType (Y i).ground] {l : Fin n}
    (m : Hermitian.Metric (line R l)) (u : Cutoff P)

namespace LogCorrection


def flatOpen : Set P.Orbits :=
  {v | ∃ t : P.Objects, P.orbit t = v ∧ FlatNear m t.1 t.2.val}

theorem mem_flatOpen (t : P.Objects) :
    P.orbit t ∈ flatOpen m ↔ FlatNear m t.1 t.2.val := by
  constructor
  · rintro ⟨u,he,h⟩
    obtain ⟨a⟩ := (P.orbit_eq t u).mp he.symm
    exact h.along m t.2.property u.2.property a
  · exact fun h => ⟨t,rfl,h⟩

theorem open_flatOpen : IsOpen (flatOpen m) := by
  apply (P.orbit_isOpen _).mpr
  intro i
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have h := ((mem_flatOpen m ⟨i,x⟩).mp hx).open_near m
  filter_upwards [(continuous_subtype_val.tendsto x).eventually h] with y hy
  exact (mem_flatOpen m ⟨i,y⟩).mpr hy

include m in
theorem flat_finite {K : Set P.Orbits} (hk : K.Finite) :
    ∃ m' : Hermitian.Metric (line R l), K ⊆ flatOpen m' := by
  classical
  let rep (z : P.Orbits) := (P.orbit_surjective z).choose
  let site (z : P.Orbits) : Site P := ⟨(rep z).1,(rep z).2.val,(rep z).2.property⟩
  obtain ⟨m',hm'⟩ := flat_sites m (hk.image site).toFinset
  refine ⟨m',fun z hz => ⟨rep z,(P.orbit_surjective z).choose_spec,?_⟩⟩
  exact hm' (site z) ((hk.image site).mem_toFinset.mpr (Set.mem_image_of_mem _ hz))
end LogCorrection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
