import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedOrbitLimit

/-! Compactness supplies finitely many compact cores in genuine marked charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}
variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

namespace Cutoff
variable (u : Cutoff P) (R : P.Pairs)

def saturation : Set P.Orbits :=
  {b | ∃ x : P.Objects, P.orbit x = b ∧ u.active x.1 x.2.val}

theorem mem_saturation (x : P.Objects) :
    P.orbit x ∈ u.saturation ↔ u.active x.1 x.2.val := by
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨a⟩ := (P.orbit_eq x y).mp hy.symm
    exact u.active_transfer a h
  · exact fun h => ⟨x,rfl,h⟩

include R in
theorem open_saturation : IsOpen u.saturation := by
  apply (P.orbit_isOpen _).mpr
  intro i
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have ha : u.active i x.val := (u.mem_saturation ⟨i,x⟩).mp hx
  have h := u.meets_open (R := R) le_rfl x.property (u.active_iff.mp ha)
  filter_upwards [(continuous_subtype_val.tendsto x).eventually h] with y hy
  exact (u.mem_saturation ⟨i,y⟩).mpr (u.active_iff.mpr hy)

end Cutoff

theorem saturations_cover (P : Pieces Y d) (b : P.Orbits) : ∃ u : Cutoff P, b ∈ u.saturation := by
  obtain ⟨⟨i,x⟩,rfl⟩ := P.orbit_surjective b
  obtain ⟨u,hu,_,he⟩ := cutoff_at P i x.val
    ((P i).coordinates.isOpen.mem_nhds x.property) Set.Subset.rfl
  have hp : 0 < u.weight x.val := he.symm ▸ one_pos
  refine ⟨u,(u.mem_saturation _).mpr (u.active_iff.mpr ⟨x.val,u.supported _ hp.ne',hp,?_⟩)⟩
  rw [hu]
  exact ⟨𝟙 _⟩

structure FiniteCover (P : Pieces Y d) (N : ℕ) where
  piece : Fin N → Cutoff P
  covers : ∀ i z, z ∈ (P i).coordinates.domain → ∃ a, (piece a).active i z

variable (P) (R : P.Pairs)

include R in
theorem finite_cover [CompactSpace P.Orbits] :
    ∃ N, Nonempty (FiniteCover P N) := by
  classical
  have h : Set.univ ⊆ ⋃ u : Cutoff P, u.saturation :=
    fun b _ => Set.mem_iUnion.mpr (P.saturations_cover b)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover _ (fun u => u.open_saturation R) h
  let e := Fintype.equivFin ↥t
  refine ⟨_,⟨enumerate e ht⟩⟩
where
  enumerate {t : Finset (Cutoff P)} {N : ℕ} (e : ↥t ≃ Fin N)
      (h : Set.univ ⊆ ⋃ u ∈ t, u.saturation) : FiniteCover P N := by
    refine ⟨fun k => (e.symm k).val, fun i z hz => ?_⟩
    obtain ⟨u,hu,h⟩ := Set.mem_iUnion₂.mp (h (Set.mem_univ (P.orbit ⟨i,z,hz⟩)))
    refine ⟨e ⟨u,hu⟩,?_⟩
    rw [e.symm_apply_apply]
    exact (u.mem_saturation _).mp h

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
