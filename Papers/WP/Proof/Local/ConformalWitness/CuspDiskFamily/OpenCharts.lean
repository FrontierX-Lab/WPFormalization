import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.FilledTopology

noncomputable section
open Set Complex Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Distinct filled charts retain the disjointness of their ORIGINAL cusp
regions, including their distinct newly adjoined zero points. -/
theorem centerChart_ranges_disjoint (c d : ParabolicCuspClass Γ) (hcd : c ≠ d) :
    Disjoint (Set.range (centerChart Γ c)) (Set.range (centerChart Γ d)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  by_cases hu : u.val = 0
  · by_cases hv0 : v.val = 0
    · have he : d = c := (show Function.Injective (newPoint Γ) from Sum.inr_injective)
        (by simpa [centerChart, hu, hv0] using hv)
      exact hcd he.symm
    · simp [centerChart, hu, hv0, oldPoint, newPoint] at hv
  · by_cases hv0 : v.val = 0
    · simp [centerChart, hu, hv0, oldPoint, newPoint] at hv
    · have he : classDiskMap Γ fillCut (by norm_num) c ⟨u.val, hu, u.property⟩ =
          classDiskMap Γ fillCut (by norm_num) d ⟨v.val, hv0, v.property⟩ :=
        (show Function.Injective (oldPoint Γ) from Sum.inl_injective)
          (by simpa [centerChart, hu, hv0] using hv.symm)
      exact Set.disjoint_left.mp
        (classDiskMap_closed_ranges_disjoint Γ fillCut (by norm_num) (by norm_num) hcd)
        (subset_closure ⟨_, rfl⟩) (subset_closure ⟨_, he.symm⟩)

theorem oldPoint_preimage_center_image (c : ParabolicCuspClass Γ) (U : Set FillDisk) :
    oldPoint Γ ⁻¹' (centerChart Γ c '' U) =
      classDiskMap Γ fillCut (by norm_num) c '' (punctureInclusion ⁻¹' U) := by
  ext p
  constructor
  · rintro ⟨v, hv, he⟩
    by_cases hv0 : v.val = 0
    · simp [centerChart, hv0, newPoint, oldPoint] at he
    · refine ⟨⟨v.val, hv0, v.property⟩, hv, ?_⟩
      exact (show Function.Injective (oldPoint Γ) from Sum.inl_injective)
        (by simpa [centerChart, hv0] using he)
  · rintro ⟨w, hw, he⟩
    refine ⟨punctureInclusion w, hw, ?_⟩
    rw [centerChart_puncture, he]

theorem centerChart_isOpenMap (c : ParabolicCuspClass Γ) : IsOpenMap (centerChart Γ c) := by
  intro U hU
  apply (isOpen_filled_iff Γ _).mpr
  constructor
  · rw [oldPoint_preimage_center_image]
    exact (classDiskMap_isOpenEmbedding Γ fillCut (by norm_num) (by norm_num) c).isOpenMap _
      (punctureInclusion_isOpenEmbedding.continuous.isOpen_preimage U hU)
  · intro d
    by_cases hd : d = c
    · subst d
      rwa [Set.preimage_image_eq U (centerChart_injective Γ c)]
    · have he : centerChart Γ d ⁻¹' (centerChart Γ c '' U) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨u, _, hu⟩ := hv
        exact Set.disjoint_left.mp (centerChart_ranges_disjoint Γ c d (Ne.symm hd))
          ⟨u, hu⟩ ⟨v, rfl⟩
      rw [he]
      exact isOpen_empty

theorem centerChart_isOpenEmbedding (c : ParabolicCuspClass Γ) :
    IsOpenEmbedding (centerChart Γ c) :=
  .of_continuous_injective_isOpenMap (continuous_centerChart Γ c)
    (centerChart_injective Γ c) (centerChart_isOpenMap Γ c)

theorem glueMap_surjective : Function.Surjective (glueMap Γ) := by
  intro p
  cases p with
  | inl x => exact ⟨Sum.inl x, rfl⟩
  | inr c =>
    refine ⟨Sum.inr ⟨c, ⟨0, ?_⟩⟩, ?_⟩
    · simpa only [norm_zero] using cuspDiskRadius_pos fillCut
    · simp [glueMap, centerChart, newPoint]
      rfl

theorem glueMap_isOpenQuotientMap : IsOpenQuotientMap (glueMap Γ) := by
  refine ⟨glueMap_surjective Γ, continuous_coinduced_rng, ?_⟩
  apply isOpenMap_sumElim.mpr
  exact ⟨oldPoint_isOpenMap Γ, isOpenMap_sigma.mpr (centerChart_isOpenMap Γ)⟩

/-- A countable base is DERIVED from the actual countable original cusp
class set and the proved open quotient map. -/
theorem filled_secondCountable : SecondCountableTopology (FilledPoint Γ) := by
  let : Countable (ParabolicCuspClass Γ) := countable_original_cusp_classes Γ
  exact (glueMap_isOpenQuotientMap Γ).secondCountableTopology

def AddedCenters : Set (FilledPoint Γ) := Set.range (newPoint Γ)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem addedCenters_eq_compl_old : AddedCenters Γ = (Set.range (oldPoint Γ))ᶜ := by
  change Set.range (Sum.inr : ParabolicCuspClass Γ → OrbitSurface Γ ⊕ ParabolicCuspClass Γ) =
    (Set.range (Sum.inl : OrbitSurface Γ → OrbitSurface Γ ⊕ ParabolicCuspClass Γ))ᶜ
  ext p
  cases p <;> simp

theorem isClosed_addedCenters : IsClosed (AddedCenters Γ) := by
  rw [addedCenters_eq_compl_old]
  exact (oldPoint_isOpenEmbedding Γ).isOpen_range.isClosed_compl

theorem newPoint_mem_center_range (c d : ParabolicCuspClass Γ) :
    newPoint Γ c ∈ Set.range (centerChart Γ d) ↔ c = d := by
  constructor
  · rintro ⟨v, hv⟩
    by_cases hv0 : v.val = 0
    · exact ((show Function.Injective (newPoint Γ) from Sum.inr_injective)
      (by simpa [centerChart, hv0] using hv)).symm
    · simp [centerChart, hv0, oldPoint, newPoint] at hv
  · rintro rfl
    exact ⟨⟨0, by simpa only [norm_zero] using cuspDiskRadius_pos fillCut⟩, by simp [centerChart]⟩

/-- The ACTUAL added centers are closed AND discrete in the filled topology,
not just a countable abstract label set. -/
theorem discrete_addedCenters : DiscreteTopology (AddedCenters Γ) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  rintro ⟨x, hx⟩
  obtain ⟨c, rfl⟩ := hx
  have he : (Subtype.val : AddedCenters Γ → FilledPoint Γ) ⁻¹'
      Set.range (centerChart Γ c) = {⟨newPoint Γ c, ⟨c, rfl⟩⟩} := by
    ext y
    constructor
    · intro hy
      obtain ⟨d, hd⟩ := y.property
      have hdc : d = c := (newPoint_mem_center_range Γ d c).mp (hd ▸ hy)
      subst d
      exact Set.mem_singleton_iff.mpr (Subtype.ext hd.symm)
    · rintro rfl
      exact (newPoint_mem_center_range Γ c c).mpr rfl
  have ho : IsOpen ((Subtype.val : AddedCenters Γ → FilledPoint Γ) ⁻¹'
      Set.range (centerChart Γ c)) :=
    (centerChart_isOpenEmbedding Γ c).isOpen_range.preimage continuous_subtype_val
  rwa [he] at ho

omit [IsCancelSMul Γ ℍ] in
theorem countable_addedCenters : (AddedCenters Γ).Countable := by
  let : Countable (ParabolicCuspClass Γ) := countable_original_cusp_classes Γ
  exact Set.countable_range (newPoint Γ)

end WP.V5.Local.ConformalWitness.CuspDiskFamily
