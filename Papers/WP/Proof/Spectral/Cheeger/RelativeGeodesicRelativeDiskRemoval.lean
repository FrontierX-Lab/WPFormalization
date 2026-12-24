import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDiskNeighborhood

/-! Relative surgery in a bordered surface for a disk lying in the
interior of the geometric piece. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel

/-- An interior charted disk in a bordered piece has a relatively open
connected exterior shell avoiding any prescribed closed relative set
disjoint from the disk. -/
theorem exists_exposed_projection_disk_relative_neighborhood
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set (OrbitSurface Γ)) (e : ℂ ≃ₜ ℍ)
    (hI : InjOn (OrbitSurface.projection Γ) (e '' closedBall (0 : ℂ) 1))
    (hPC : OrbitSurface.projection Γ '' (e '' closedBall (0 : ℂ) 1) ⊆ interior C)
    (W : Set C) (hW : IsOpen W)
    (hPW : (Subtype.val ⁻¹' (OrbitSurface.projection Γ '' (e '' closedBall (0 : ℂ) 1)) :
      Set C) ⊆ W) :
    ∃ U : Set C, IsOpen U ∧ U ⊆ W ∧
      (Subtype.val ⁻¹' (OrbitSurface.projection Γ '' (e '' closedBall (0 : ℂ) 1)) :
        Set C) ⊆ U ∧
      IsPreconnected (U \
        (Subtype.val ⁻¹' (OrbitSurface.projection Γ '' (e '' closedBall (0 : ℂ) 1)))) := by
  let i : C → OrbitSurface Γ := Subtype.val
  let P := OrbitSurface.projection Γ '' (e '' closedBall (0 : ℂ) 1)
  obtain ⟨O, hO, hOW⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hW
  have hPO : P ⊆ O ∩ interior C := by
    intro y hy
    have hyC := hPC hy
    have : (⟨y, interior_subset hyC⟩ : C) ∈ W := hPW hy
    rw [← hOW] at this
    exact ⟨this, hyC⟩
  obtain ⟨U, hU, hUO, hPU, hConn⟩ :=
    exists_exposed_projection_disk_neighborhood Γ e (O ∩ interior C)
      (hO.inter isOpen_interior) hI hPO
  have hOff : U \ P ⊆ C := fun _ hx => interior_subset (hUO hx.1).2
  have hpre : IsPreconnected (i ⁻¹' (U \ P)) := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hOff]
    exact hConn
  refine ⟨i ⁻¹' U, hU.preimage continuous_subtype_val, ?_, ?_, hpre⟩
  · rw [← hOW]
    exact preimage_mono (hUO.trans inter_subset_left)
  · exact preimage_mono hPU

/-- Relative removal of an interior disk bounded by a component of the
original interface. Compact connected components disjoint from its
boundary may also lie inside the disk. The actual changed frontier and
the full disk area charge are quantified in the original relative space. -/
theorem remove_interior_projection_disk_of_finite_frontier
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set (OrbitSurface Γ)) (μ : Measure C) [IsFiniteMeasure μ] (e : ℂ ≃ₜ ℍ)
    (hI : InjOn (OrbitSurface.projection Γ) (e '' closedBall (0 : ℂ) 1))
    (hPC : OrbitSurface.projection Γ '' (e '' closedBall (0 : ℂ) 1) ⊆ interior C)
    (D : Set C) (hD : IsOpen D) {ι : Type*} (s : Finset ι) (A : ι → Set C)
    (hA : ∀ i ∈ s, IsCompact (A i)) (hconnA : ∀ i ∈ s, IsPreconnected (A i))
    (hAvoid : ∀ i ∈ s, Disjoint (A i)
      (frontier (Subtype.val ⁻¹' (OrbitSurface.projection Γ ''
        (e '' closedBall (0 : ℂ) 1)) : Set C)))
    (hCover : frontier D ⊆
      (Subtype.val ⁻¹' (OrbitSurface.projection Γ '' (e '' closedBall (0 : ℂ) 1)) :
        Set C) ∪ (⋃ i ∈ s, A i)) :
    ∃ E : Set C, IsOpen E ∧
      frontier E = frontier D \
        (Subtype.val ⁻¹' (OrbitSurface.projection Γ '' (e '' closedBall (0 : ℂ) 1))) ∧
      |μ.real E - μ.real D| ≤
        μ.real (Subtype.val ⁻¹' (OrbitSurface.projection Γ '' (e '' closedBall (0 : ℂ) 1))) := by
  let P : Set C := Subtype.val ⁻¹'
    (OrbitSurface.projection Γ '' (e '' closedBall (0 : ℂ) 1))
  have hP : IsClosed P :=
    (((isCompact_closedBall _ _).image e.continuous).image
      (OrbitSurface.continuous_projection Γ)).isClosed.preimage continuous_subtype_val
  obtain ⟨T, hT, hPT, hSub⟩ :=
    exists_closed_outside_frontier_of_finite_components P hP s A hA hconnA hAvoid
  obtain ⟨U, hU, hUT, hPU, hConn⟩ := exists_exposed_projection_disk_relative_neighborhood
    Γ C e hI hPC Tᶜ hT.isOpen_compl (Set.disjoint_left.mp hPT)
  apply remove_closed_disk_frontier_area μ D P U hD hP hU hPU hConn
  refine Set.disjoint_left.mpr (fun x hx hDx => ?_)
  have hxPT : x ∈ P ∪ T := (hCover.trans (union_subset subset_union_left hSub)) hDx
  exact hxPT.elim hx.2 (hUT hx.1)

end WP.Spectral.RelativeGeodesic
