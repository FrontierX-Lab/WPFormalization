import Papers.WP.Proof.AlgebraicGeometry.ActualComplexOrbitIsolate

/-! Compact neighbourhoods isolating a chart representative of a marked orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Set Function
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} (R : P.Pairs) {i : Index Y} {x : Model d}

include R in
theorem orbit_open (U : Set (Model d)) (ho : IsOpen U) (hs : U ⊆ (P i).coordinates.domain) :
    IsOpen (range (fun y : U => P.orbit ⟨i,y.val,hs y.property⟩)) := by
  apply (P.orbit_isOpen _).mpr
  intro j
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨y,he⟩
  obtain ⟨u,hu,hk,hw⟩ := cutoff_at P i y.val (ho.mem_nhds y.property) hs
  have h : P.orbit ⟨j,z⟩ ∈ u.saturation := by
    rw [← show P.orbit ⟨i,y.val,hs y.property⟩ = P.orbit ⟨j,z⟩ from he]
    have hp : 0 < u.weight y.val := hw.symm ▸ one_pos
    refine (u.mem_saturation _).mpr (u.active_iff.mpr ⟨y.val,u.supported _ hp.ne',hp,?_⟩)
    rw [hu]
    exact ⟨𝟙 _⟩
  have ht := (P.orbit_isOpen _).mp (u.open_saturation R) j
  filter_upwards [ht.mem_nhds h] with w hw'
  have ha := (u.mem_saturation ⟨j,w⟩).mp hw'
  obtain ⟨v,hv,_,a⟩ := u.active_iff.mp ha
  rw [hu] at a
  exact ⟨⟨v,hk hv⟩,((P.orbit_eq _ _).mpr a).symm⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
