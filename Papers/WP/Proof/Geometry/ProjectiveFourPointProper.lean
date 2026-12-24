import Papers.WP.Proof.Geometry.ProjectiveFourPointFibers

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open Matrix OnePoint Set Topology

/-- Every point above a base patch is already in the corresponding total-space patch. -/
theorem includePatch_range (i : Fin 3) :
    range (includePatch i) = fourPointParameter ⁻¹' range (basePatch i) := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨⟨parameter q.val, q.property⟩, rfl⟩
  · rintro ⟨u, hu⟩
    by_cases h0 : u.val = 0
    · have hp : fourPointParameter p = boundaryPoint i :=
        hu.symm.trans ((basePatch_eq_boundary_iff i i u).mpr ⟨rfl, h0⟩)
      have hm : p ∈ range (boundaryFiberMap i) := by
        rw [boundaryFiberMap_range]
        exact hp
      obtain ⟨q, rfl⟩ := hm
      exact ⟨centralPatch q, rfl⟩
    · let us : SmoothBase := ⟨u.val, h0, u.property⟩
      have hb : basePatch i u = ((boundaryBaseHomeomorph i us).val : PLine) :=
        (boundaryBaseHomeomorph_coe i us).symm
      obtain ⟨x, hx⟩ := smooth_fiber_surjective (boundaryBaseHomeomorph i us) p
        (hu.symm.trans hb)
      exact ⟨commonEmbedding i (boundaryBaseHomeomorph i us, x),
        (commonSmoothGlobal_in_any_patch i _).symm.trans hx⟩

/-- The quotient topology is Hausdorff, including at the three added nodal fibers. -/
instance : T2Space FourPointTotal where
  t2 p q hpq := by
    by_cases hb : fourPointParameter p = fourPointParameter q
    · obtain ⟨i, u, hu⟩ := basePatch_cover (fourPointParameter p)
      have hp : p ∈ range (includePatch i) := by
        rw [includePatch_range]
        exact ⟨u, hu⟩
      have hq : q ∈ range (includePatch i) := by
        rw [includePatch_range]
        exact ⟨u, hu.trans hb⟩
      obtain ⟨x, rfl⟩ := hp
      obtain ⟨y, rfl⟩ := hq
      have hxy : x ≠ y := fun h => hpq (congrArg (includePatch i) h)
      obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation hxy
      refine ⟨includePatch i '' U, includePatch i '' V,
        (includePatch_isOpenEmbedding i).isOpenMap _ hU,
        (includePatch_isOpenEmbedding i).isOpenMap _ hV, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, ?_⟩
      rw [Set.disjoint_left] at hUV ⊢
      rintro z ⟨a, ha, he⟩ ⟨b, hb, hf⟩
      have hab := (includePatch_isOpenEmbedding i).injective (he.trans hf.symm)
      exact hUV ha (hab.symm ▸ hb)
    · obtain ⟨U, V, hU, hV, hp, hq, hUV⟩ := t2_separation hb
      exact ⟨fourPointParameter ⁻¹' U, fourPointParameter ⁻¹' V,
        hU.preimage continuous_fourPointParameter, hV.preimage continuous_fourPointParameter,
        hp, hq, hUV.preimage _⟩

def stableProjection (p : StablePatch) : StableBase := ⟨parameter p.val, p.property⟩

theorem stableProjection_isProperMap : IsProperMap stableProjection :=
  parameter_isProperMap.restrictPreimage {u : ℂ | u ≠ 1}

def basePatchHomeomorph (i : Fin 3) : StableBase ≃ₜ range (basePatch i) :=
  (basePatch_isOpenEmbedding i).isEmbedding.toHomeomorph

def totalOverPatchHomeomorph (i : Fin 3) :
    StablePatch ≃ₜ {p : FourPointTotal // fourPointParameter p ∈ range (basePatch i)} :=
  (includePatch_isOpenEmbedding i).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (includePatch_range i))

theorem restrictedParameter_eq (i : Fin 3) :
    (range (basePatch i)).restrictPreimage fourPointParameter =
      basePatchHomeomorph i ∘ stableProjection ∘ (totalOverPatchHomeomorph i).symm := by
  funext p
  obtain ⟨q, rfl⟩ := (totalOverPatchHomeomorph i).surjective p
  apply Subtype.ext
  change fourPointParameter (includePatch i q) =
    basePatch i (stableProjection ((totalOverPatchHomeomorph i).symm
      (totalOverPatchHomeomorph i q)))
  rw [(totalOverPatchHomeomorph i).symm_apply_apply]
  rfl

theorem restrictedParameter_isProperMap (i : Fin 3) :
    IsProperMap ((range (basePatch i)).restrictPreimage fourPointParameter) := by
  rw [restrictedParameter_eq]
  exact (basePatchHomeomorph i).isProperMap.comp
    (stableProjection_isProperMap.comp (totalOverPatchHomeomorph i).symm.isProperMap)

def baseOpenCover (i : Fin 3) : TopologicalSpace.Opens PLine :=
  ⟨range (basePatch i), (basePatch_isOpenEmbedding i).isOpen_range⟩

theorem baseOpenCover_covers : TopologicalSpace.IsOpenCover baseOpenCover := by
  apply TopologicalSpace.IsOpenCover.of_sets
  apply eq_univ_of_forall
  intro b
  obtain ⟨i, u, rfl⟩ := basePatch_cover b
  exact mem_iUnion.mpr ⟨i, u, rfl⟩

theorem fourPointParameter_isClosedMap : IsClosedMap fourPointParameter :=
  baseOpenCover_covers.isClosedMap_iff_restrictPreimage.mpr
    (fun i => (restrictedParameter_isProperMap i).isClosedMap)

/-- Properness is proved on the actual quotient family by the original proper local models. -/
theorem fourPointParameter_isProperMap : IsProperMap fourPointParameter := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨continuous_fourPointParameter, fourPointParameter_isClosedMap, fun b => ?_⟩
  exact isCompact_iff_compactSpace.mpr (global_fiber_compact b)

instance : CompactSpace FourPointTotal := by
  apply isCompact_univ_iff.mp
  simpa only [preimage_univ] using fourPointParameter_isProperMap.isCompact_preimage
    (isCompact_univ : IsCompact (univ : Set PLine))

end WP.Geometry.ProjectiveNodal
