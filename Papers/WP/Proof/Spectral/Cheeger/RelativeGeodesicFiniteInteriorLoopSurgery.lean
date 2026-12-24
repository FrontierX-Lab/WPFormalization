import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicInteriorLoopSurgery

/-! Finite removal of interior Jordan-loop components of an actual
relative interface. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Topology.SimpleLoopPrimitive

/-- A finite selected family of interior Jordan loops may be removed
from the actual relative interface. Each selected original component is
charged once. The remaining relative frontier lies in the original
frontier with those components deleted. -/
theorem remove_finite_interior_jordan_loops_area_le_total_length
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (base : C) (hInv : Invariant Γ C) (hC : IsClosed C)
    (hConv : Convex ℝ (klein '' C)) [IsFiniteMeasure (canonicalArea Γ C)]
    {ι : Type*} (s t : Finset ι) (hST : s ⊆ t)
    (A : ι → Set (Space Γ C)) (f : ι → ClosedLoop (OrbitSurface Γ))
    (d : ∀ i ∈ s, DiskBoundedBy (f i))
    (hf : ∀ i ∈ s, (f i).trace ⊆ interior (imageDomain Γ C))
    (hTrace : ∀ i ∈ s, A i = Subtype.val ⁻¹' (f i).trace)
    (hFin : ∀ i ∈ s, (Measure.hausdorffMeasure 1 : Measure (Space Γ C)) (A i) ≠ ⊤)
    (hCompact : ∀ i ∈ t, IsCompact (A i))
    (hConn : ∀ i ∈ t, IsPreconnected (A i))
    (hDisjoint : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (A i) (A j))
    (D : Set (Space Γ C)) (hD : IsOpen D) (hCover : frontier D ⊆ ⋃ i ∈ t, A i) :
    ∃ E : Set (Space Γ C), IsOpen E ∧
      frontier E ⊆ frontier D \ (⋃ i ∈ s, A i) ∧
      |(canonicalArea Γ C).real E - (canonicalArea Γ C).real D| ≤
        ∑ i ∈ s, (Measure.hausdorffMeasure 1 : Measure (Space Γ C)).real (A i) := by
  classical
  induction s using Finset.induction_on generalizing t D with
  | empty => exact ⟨D, hD, by simp, by simp⟩
  | @insert i s hi ih =>
    have hiS : i ∈ insert i s := Finset.mem_insert_self i s
    have hiT : i ∈ t := hST hiS
    have hTail {j : ι} (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have hT {j : ι} (hj : j ∈ t.erase i) : j ∈ t := (Finset.mem_erase.mp hj).2
    have hS' : s ⊆ t.erase i := fun j hj => Finset.mem_erase.mpr
      ⟨fun e => hi (e ▸ hj), hST (hTail hj)⟩
    have hCover' : frontier D ⊆ (Subtype.val ⁻¹' (f i).trace) ∪ ⋃ j ∈ t.erase i, A j := by
      rw [← hTrace i hiS]
      intro x hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hCover hx)
      by_cases he : j = i
      · exact Or.inl (he ▸ hxj)
      · exact Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨he, hj⟩, hxj⟩)
    obtain ⟨D', hD', hNo, hSub, _hLength, hArea⟩ :=
      remove_interior_jordan_loop_area_le_length Γ C base hInv hC hConv (f i) (d i hiS)
        (hf i hiS) D hD (t.erase i) A (fun j hj => hCompact j (hT hj))
        (fun j hj => hConn j (hT hj))
        (fun j hj => by
          rw [← hTrace i hiS]
          exact hDisjoint j (hT hj) i hiT (Finset.mem_erase.mp hj).1)
        hCover' (hTrace i hiS ▸ hFin i hiS)
    rw [← hTrace i hiS] at hNo hArea
    have hDCover : frontier D' ⊆ ⋃ j ∈ t.erase i, A j := by
      intro x hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hCover (hSub hx))
      have hn : j ≠ i := fun he => (Set.disjoint_left.mp hNo) hx (he ▸ hxj)
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hn, hj⟩, hxj⟩
    obtain ⟨E, hE, hEFront, hEArea⟩ := ih (t.erase i) hS'
      (fun j hj => d j (hTail hj)) (fun j hj => hf j (hTail hj))
      (fun j hj => hTrace j (hTail hj)) (fun j hj => hFin j (hTail hj))
      (fun j hj => hCompact j (hT hj)) (fun j hj => hConn j (hT hj))
      (fun j hj k hk hne => hDisjoint j (hT hj) k (hT hk) hne) D' hD' hDCover
    refine ⟨E, hE, ?_, ?_⟩
    · intro x hx
      have hx' := hEFront hx
      refine ⟨hSub hx'.1, ?_⟩
      intro hxRemoved
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxRemoved
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (Set.disjoint_left.mp hNo) hx'.1 hxj
      · exact hx'.2 (mem_iUnion₂.mpr ⟨j, hj, hxj⟩)
    · calc
        _ ≤ |(canonicalArea Γ C).real E - (canonicalArea Γ C).real D'| +
            |(canonicalArea Γ C).real D' - (canonicalArea Γ C).real D| := abs_sub_le _ _ _
        _ ≤ (∑ j ∈ s, (Measure.hausdorffMeasure 1 : Measure (Space Γ C)).real (A j)) +
            (Measure.hausdorffMeasure 1 : Measure (Space Γ C)).real (A i) :=
          add_le_add hEArea hArea
        _ = _ := by rw [Finset.sum_insert hi, add_comm]

/-- M.1's finite interior contractible-loop removal. The actual Jordan disks
are obtained from the existing ordinary null-simple-loop theorem. -/
theorem remove_finite_interior_null_loops_area_le_total_length
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (base : C) (hInv : Invariant Γ C) (hC : IsClosed C)
    (hConv : Convex ℝ (klein '' C)) [IsFiniteMeasure (canonicalArea Γ C)]
    {ι : Type*} (s t : Finset ι) (hST : s ⊆ t)
    (A : ι → Set (Space Γ C)) (f : ι → ClosedLoop (OrbitSurface Γ))
    (hSimple : ∀ i ∈ s, (f i).Simple) (hNull : ∀ i ∈ s, basedClass (f i) = 1)
    (hf : ∀ i ∈ s, (f i).trace ⊆ interior (imageDomain Γ C))
    (hTrace : ∀ i ∈ s, A i = Subtype.val ⁻¹' (f i).trace)
    (hFin : ∀ i ∈ s, (Measure.hausdorffMeasure 1 : Measure (Space Γ C)) (A i) ≠ ⊤)
    (hCompact : ∀ i ∈ t, IsCompact (A i))
    (hConn : ∀ i ∈ t, IsPreconnected (A i))
    (hDisjoint : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (A i) (A j))
    (D : Set (Space Γ C)) (hD : IsOpen D) (hCover : frontier D ⊆ ⋃ i ∈ t, A i) :
    ∃ E : Set (Space Γ C), IsOpen E ∧
      frontier E ⊆ frontier D \ (⋃ i ∈ s, A i) ∧
      |(canonicalArea Γ C).real E - (canonicalArea Γ C).real D| ≤
        ∑ i ∈ s, (Measure.hausdorffMeasure 1 : Measure (Space Γ C)).real (A i) := by
  let d (i : ι) (hi : i ∈ s) : DiskBoundedBy (f i) := Classical.choice
    (WP.V5.Local.ConformalWitness.OrdinaryNullJordan.null_simple_disk Γ (f i)
      (hSimple i hi) (hNull i hi))
  exact remove_finite_interior_jordan_loops_area_le_total_length Γ C base hInv hC hConv
    s t hST A f d hf hTrace hFin hCompact hConn hDisjoint D hD hCover

end WP.Spectral.RelativeGeodesic
