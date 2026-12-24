import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFlatOpen

/-! Subordinate normalized chart cutoffs on compact orbit spaces. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}
variable {i : Index Y} {x : Model d} (R : P.Pairs)

theorem orbit_eventually {U : Set P.Orbits} (hu : IsOpen U)
    (hx : x ∈ (P i).coordinates.domain) (h : P.orbit ⟨i, x, hx⟩ ∈ U) :
    ∀ᶠ t in 𝓝 x, ∃ ht : t ∈ (P i).coordinates.domain, P.orbit ⟨i, t, ht⟩ ∈ U := by
  let z : ↥(P i).coordinates.domain := ⟨x, hx⟩
  have he := ((P.orbit_isOpen _).mp hu i).mem_nhds (x := z) h
  filter_upwards [(P i).coordinates.isOpen.isOpenMap_subtype_val.image_mem_nhds he] with t ht
  obtain ⟨a, ha, rfl⟩ := ht
  exact ⟨a.property, ha⟩

def Cutoff.supportsIn (u : Cutoff P) (K : Set P.Orbits) : Prop :=
  ∀ (j : Index Y) (y : Model d) (hy : y ∈ (P j).coordinates.domain),
    ∀ _ : P.Sheets j u.target y u.support, P.orbit ⟨j, y, hy⟩ ∈ K

theorem Cutoff.mass_mem (u : Cutoff P) {K : Set P.Orbits} (h : u.supportsIn K)
    (hx : x ∈ (P i).coordinates.domain) (he : mass R u i x ≠ 0) :
    P.orbit ⟨i, x, hx⟩ ∈ K := by
  by_contra hn
  apply he
  rw [mass_sheets R u hx]
  exact finsum_eq_zero_of_forall_eq_zero fun a => (hn (h i x hx a)).elim

theorem saturation_within (b : P.Orbits) (K : Set P.Orbits) (hK : K ∈ 𝓝 b) :
    ∃ u : Cutoff P, b ∈ u.saturation ∧ u.supportsIn K := by
  obtain ⟨⟨i, x⟩, rfl⟩ := P.orbit_surjective b
  let V := (fun y : ↥(P i).coordinates.domain => P.orbit ⟨i, y⟩) ⁻¹' K
  have hV : V ∈ 𝓝 x :=
    (P.orbit_continuous.comp (@continuous_sigmaMk (Index Y)
      (fun j : Index Y => ↥(P j).coordinates.domain) _ i)).continuousAt.preimage_mem_nhds hK
  have hB : Subtype.val '' V ∈ 𝓝 x.val :=
    (P i).coordinates.isOpen.isOpenMap_subtype_val.image_mem_nhds hV
  obtain ⟨u, hu, hs, he⟩ := cutoff_at P i x.val hB (Set.image_subset_iff.mpr
    (fun y _ => y.property))
  have hp : 0 < u.weight x.val := he.symm ▸ one_pos
  refine ⟨u, (u.mem_saturation _).mpr (u.active_iff.mpr ⟨x.val, u.supported _ hp.ne', hp, ?_⟩), ?_⟩
  · rw [hu]
    exact ⟨𝟙 _⟩
  rintro j y hy ⟨⟨z, hz⟩, a⟩
  obtain ⟨w, hw, rfl⟩ := hs hz
  change P.curve j y ⟶ P.curve u.target w.val at a
  rw [hu] at a
  rw [(P.orbit_eq ⟨j, y, hy⟩ ⟨i, w⟩).mpr ⟨a⟩]
  exact hw

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
