import Papers.WP.Proof.AlgebraicGeometry.ActualComplexOrbitClosedCutoff

/-! Regularity from the trace of a bump on a single genuine chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}

theorem closed_neighbourhood (R : P.Pairs) (z : P.Orbits) (W : Set P.Orbits)
    (hw : W ∈ 𝓝 z) : ∃ B ∈ 𝓝 z, IsClosed B ∧ B ⊆ W := by
  obtain ⟨⟨i,x⟩, rfl⟩ := P.orbit_surjective z
  let U := (P i).coordinates.domain
  have hV : (fun y : ↥U => P.orbit ⟨i,y⟩) ⁻¹' W ∈ 𝓝 x :=
    (P.orbit_continuous.comp continuous_sigmaMk).continuousAt.preimage_mem_nhds hw
  let V := (fun y : ↥U => P.orbit ⟨i,y⟩) ⁻¹' W
  have hU := (P i).coordinates.isOpen
  have hB : Subtype.val '' V ∈ 𝓝 x.val :=
    hU.isOpenMap_subtype_val.image_mem_nhds hV
  obtain ⟨u, hu, hs, he⟩ := cutoff_at P i x.val hB (Set.image_subset_iff.mpr
    (fun y _ => y.property))
  have hm : u.meets i x.val (1 / 2) := by
    have hp : 1 / 2 < u.weight x.val := by rw [he]; norm_num
    refine ⟨_, u.supported _ (lt_trans (by norm_num) hp).ne', hp, ?_⟩
    rw [hu]
    exact ⟨𝟙 _⟩
  refine ⟨u.core, u.core_neighbourhood R _ hm, u.closed_core R, ?_⟩
  rintro _ ⟨y, rfl, w, hw₀, _, a⟩
  obtain ⟨b, hb, rfl⟩ := hs hw₀
  rw [hu] at a
  rw [(P.orbit_eq y ⟨i,b⟩).mpr a]
  exact hb

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
