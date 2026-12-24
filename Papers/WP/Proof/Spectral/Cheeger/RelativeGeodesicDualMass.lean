import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDualVertices
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicConnectedRealization

/-! The actual areas of the original complementary chambers and the two sides. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C
local notation "ν" => canonicalArea Γ C

include hf hz in
/-- The sum of the masses of any block is the area of its union of chambers. -/
theorem finiteCut_complementBlock_mass (D : Set X) {n : ℕ}
    (e : Fin n ≃ ConnectedComponents ((frontier D)ᶜ : Set X)) (U : Finset (Fin n)) :
    (∑ j ∈ U, (ν).real (geodesicComplementRegion Δ F z D (e j))) =
      (ν).real (⋃ j ∈ U, geodesicComplementRegion Δ F z D (e j)) := by
  have : IsFiniteMeasure ν := ⟨lt_of_le_of_lt (canonicalArea_le_ambient Δ F z hz)
    (lt_top_iff_ne_top.mpr hf)⟩
  let : LocallyPathConnectedSpace X := finiteCut_locallyPathConnectedSpace Δ F z
  symm
  apply measureReal_biUnion_finset
  · intro i _ j _ h
    exact complementRegion_disjoint (e.injective.ne h)
  · intro j _
    exact (complementRegion_open isClosed_frontier (e j)).measurableSet
  · exact fun _ _ => measure_ne_top ν _

/-- The chamber masses sum to the area of the piece. One block consists of
the chambers of the smaller of the two original open sides. -/
theorem finiteGeodesicPartition_vertex_mass {D : Set X}
    (P : FiniteGeodesicPartition Δ hf F hs hd z hz D) {n : ℕ}
    (e : Fin n ≃ ConnectedComponents ((frontier D)ᶜ : Set X)) :
    (∑ j, (ν).real (geodesicComplementRegion Δ F z D (e j))) = (ν).real univ ∧
      ∃ U : Finset (Fin n),
        ((⋃ j ∈ U, geodesicComplementRegion Δ F z D (e j)) = D ∨
          (⋃ j ∈ U, geodesicComplementRegion Δ F z D (e j)) = interior Dᶜ) ∧
        (∑ j ∈ U, (ν).real (geodesicComplementRegion Δ F z D (e j))) =
          smallerSideArea Γ C D := by
  classical
  have : IsFiniteMeasure ν := ⟨lt_of_le_of_lt (canonicalArea_le_ambient Δ F z hz)
    (lt_top_iff_ne_top.mpr hf)⟩
  let R (j : Fin n) := geodesicComplementRegion Δ F z D (e j)
  let E := interior Dᶜ
  have hCover : (⋃ j, R j) = (frontier D)ᶜ :=
    (e.surjective.iUnion_comp (complementRegion (frontier D))).trans
      (iUnion_complementRegion (frontier D))
  have hComplement : (frontier D)ᶜ = D ∪ E := by
    rw [compl_frontier_eq_union_interior, P.isOpen.interior_eq]
  have hDisjoint : Disjoint D E := disjoint_compl_right.mono_right interior_subset
  have hNull : ν (frontier D) = 0 :=
    finiteGeodesicPartition_frontier_area_zero Δ hf F hs hd z hz P
  refine ⟨?_, ?_⟩
  · change (∑ j, (ν).real (R j)) = (ν).real univ
    rw [finiteCut_complementBlock_mass Δ hf F z hz D e Finset.univ]
    simp only [Finset.mem_univ, iUnion_true]
    rw [hCover, measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal (measure_of_measure_compl_eq_zero (by simpa using hNull))
  have hSides (j : Fin n) : R j ⊆ D ∨ R j ⊆ E := by
    refine IsPreconnected.subset_or_subset P.isOpen isOpen_interior hDisjoint ?_
      (complementRegion_connected (e j)).isPreconnected
    rw [← hComplement]
    exact complementRegion_subset (e j)
  have hBlock (A B : Set X) (hAB : Disjoint A B) (hA : A ⊆ (frontier D)ᶜ)
      (hColor : ∀ j, R j ⊆ A ∨ R j ⊆ B) :
      ∃ U : Finset (Fin n), (⋃ j ∈ U, R j) = A := by
    let U := Finset.univ.filter (fun j => R j ⊆ A)
    refine ⟨U, ?_⟩
    refine Subset.antisymm (iUnion₂_subset fun j hj => (Finset.mem_filter.mp hj).2) ?_
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hCover.symm ▸ hA hx)
    have hR : R j ⊆ A := (hColor j).resolve_right (fun h => disjoint_left.mp hAB hx (h hj))
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩, hj⟩
  have hEArea : (ν).real E = (ν).real univ - (ν).real D := by
    rw [← measureReal_compl (μ := ν) P.isOpen.measurableSet]
    have hDiff : Dᶜ \ E = frontier D := by
      change Dᶜ \ interior Dᶜ = frontier D
      rw [← frontier_compl D, frontier, closure_compl, P.isOpen.interior_eq]
    exact congrArg ENNReal.toReal
      (measure_eq_measure_of_null_sdiff interior_subset (hDiff.symm ▸ hNull))
  have hSum (U : Finset (Fin n)) :
      (∑ j ∈ U, (ν).real (R j)) = (ν).real (⋃ j ∈ U, R j) :=
    finiteCut_complementBlock_mass Δ hf F z hz D e U
  unfold smallerSideArea
  rw [← hEArea]
  rcases le_total ((ν).real D) ((ν).real E) with h | h
  · have hD : D ⊆ (frontier D)ᶜ := by rw [hComplement]; exact subset_union_left
    obtain ⟨U, hU⟩ := hBlock D E hDisjoint hD hSides
    exact ⟨U, Or.inl hU, by rw [hSum, hU, min_eq_left h]⟩
  · have hE : E ⊆ (frontier D)ᶜ := by rw [hComplement]; exact subset_union_right
    obtain ⟨U, hU⟩ := hBlock E D hDisjoint.symm hE (fun j => (hSides j).symm)
    exact ⟨U, Or.inr hU, by rw [hSum, hU, min_eq_right h]⟩

end WP.Spectral.RelativeGeodesic

