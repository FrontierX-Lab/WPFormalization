import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedOrbitCutoffs

/-! Closed neighbourhoods in the orbit space before proving compactness. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}

namespace Cutoff

variable (u : Cutoff P)

def core : Set P.Orbits :=
  {z | ∃ y : P.Objects, z = P.orbit y ∧ u.high y.1 y.2.val}

theorem mem_core (x : P.Objects) : P.orbit x ∈ u.core ↔ u.high x.1 x.2.val := by
  constructor
  · rintro ⟨y, he, hy⟩
    obtain ⟨a⟩ := (P.orbit_eq _ _).mp he
    exact u.high_transfer a hy
  · exact fun h => ⟨x, rfl, h⟩

variable (R : P.Pairs)
include R

theorem closed_core : IsClosed u.core := by
  apply isOpen_compl_iff.mp
  apply (P.orbit_isOpen _).mpr
  intro i
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have h := u.high_closed (R := R) x.property (mt (u.mem_core ⟨i,x⟩).mpr hx)
  filter_upwards [(continuous_subtype_val.tendsto x).eventually h] with y hy
  exact mt (u.mem_core ⟨i,y⟩).mp hy

theorem core_neighbourhood (x : P.Objects) (hx : u.meets x.1 x.2.val (1 / 2)) :
    u.core ∈ 𝓝 (P.orbit x) := by
  let W : Set P.Orbits := {z | ∃ y : P.Objects, z = P.orbit y ∧ u.meets y.1 y.2.val (1 / 2)}
  have hW : IsOpen W := by
    apply (P.orbit_isOpen _).mpr
    intro i
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨z, he, w, hw, hw', ⟨a⟩⟩
    obtain ⟨b⟩ := (P.orbit_eq ⟨i,y⟩ z).mp he
    have h := u.meets_open (R := R) (by norm_num : (0:ℝ) ≤ 1 / 2) y.property
      ⟨w, hw, hw', ⟨b ≫ a⟩⟩
    filter_upwards [(continuous_subtype_val.tendsto y).eventually h] with t ht
    exact ⟨⟨i,t⟩, rfl, ht⟩
  refine mem_of_superset (hW.mem_nhds (show P.orbit x ∈ W from ⟨x, rfl, hx⟩)) ?_
  rintro _ ⟨y, rfl, hy⟩
  exact (u.mem_core y).mpr (u.high_of_meets hy)

end Cutoff

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
