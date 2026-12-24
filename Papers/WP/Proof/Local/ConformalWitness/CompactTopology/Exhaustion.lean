import Papers.WP.Proof.Local.ConformalWitness.CompactTopology.CompactHomeomorph

/-! Countably many actual finite-window compact images capture every compact
piece and every continuous compact-source map into the original quotient. -/

noncomputable section

open Set Topology
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.CompactTopology

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.Compact

/-- Actual images of open hyperbolic root balls, not a graph metric ball. -/
def openPatchImage (Gamma : SurfaceGroup) (n : ℕ) : Set (OrbitSurface Gamma) :=
  projection Gamma '' Metric.ball UpperHalfPlane.I (n : ℝ)

def closedPatchImage (Gamma : SurfaceGroup) (n : ℕ) : Set (OrbitSurface Gamma) :=
  projection Gamma '' Metric.closedBall UpperHalfPlane.I (n : ℝ)

theorem isOpen_openPatchImage (Gamma : SurfaceGroup) (n : ℕ) :
    IsOpen (openPatchImage Gamma n) :=
  (isOpenQuotientMap_projection Gamma).isOpenMap _ Metric.isOpen_ball

theorem monotone_openPatchImage (Gamma : SurfaceGroup) : Monotone (openPatchImage Gamma) := by
  intro n m hnm
  exact image_mono (Metric.ball_subset_ball (by exact_mod_cast hnm))

theorem iUnion_openPatchImage (Gamma : SurfaceGroup) :
    (⋃ n : ℕ, openPatchImage Gamma n) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨z, rfl⟩ := projection_surjective Gamma x
  obtain ⟨n, hn⟩ := exists_nat_gt (dist z UpperHalfPlane.I)
  exact mem_iUnion.mpr ⟨n, z, hn, rfl⟩

theorem isCompact_closedPatchImage (Gamma : SurfaceGroup) (n : ℕ) :
    IsCompact (closedPatchImage Gamma n) :=
  (isCompact_closedBall _ _).image (continuous_projection Gamma)

theorem openPatchImage_subset_closed (Gamma : SurfaceGroup) (n : ℕ) :
    openPatchImage Gamma n ⊆ closedPatchImage Gamma n := image_mono Metric.ball_subset_closedBall

/-- Every actual compact subset is contained in an open member of the
countable finite-window compact-image catalogue. No genus or atlas input. -/
theorem compact_subset_openPatchImage (Gamma : SurfaceGroup) {C : Set (OrbitSurface Gamma)}
    (hC : IsCompact C) : ∃ n : ℕ, C ⊆ openPatchImage Gamma n := by
  apply hC.elim_directed_cover (openPatchImage Gamma) (isOpen_openPatchImage Gamma)
  · rw [iUnion_openPatchImage]
    exact subset_univ C
  · exact (monotone_openPatchImage Gamma).directed_le

/-- The entire map of a compact source lifts continuously to one of the
actual finite deck-gluing quotients, with the original point square. This
also applies to genuine compact embedded surfaces, without assuming one. -/
theorem exists_compact_map_lift (Gamma : SurfaceGroup) {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] (f : Z → OrbitSurface Gamma) (hf : Continuous f) :
    ∃ n : ℕ, ∃ F : Z → WindowGluing Gamma (Metric.closedBall UpperHalfPlane.I (n : ℝ)) n,
      Continuous F ∧ ∀ z, (closedBallWindowHomeomorph Gamma n (F z)).val = f z := by
  obtain ⟨n, hn⟩ := compact_subset_openPatchImage Gamma (isCompact_range hf)
  have hmem (z : Z) : f z ∈ projection Gamma '' Metric.closedBall UpperHalfPlane.I (n : ℝ) :=
    openPatchImage_subset_closed Gamma n (hn (mem_range_self z))
  let g : Z → (projection Gamma '' Metric.closedBall UpperHalfPlane.I (n : ℝ)) :=
    fun z => ⟨f z, hmem z⟩
  refine ⟨n, fun z => (closedBallWindowHomeomorph Gamma n).symm (g z), ?_, ?_⟩
  · exact (closedBallWindowHomeomorph Gamma n).symm.continuous.comp (hf.subtype_mk hmem)
  · intro z
    exact congrArg Subtype.val ((closedBallWindowHomeomorph Gamma n).apply_symm_apply (g z))

/-- Every actual embedding of a compact source is represented by a genuine
embedding into one finite-window model, preserving the whole point map. This
does not assert existence of an embedded handle in the original surface. -/
theorem exists_compact_embedding_lift (Gamma : SurfaceGroup) {Z : Type*}
    [TopologicalSpace Z] [CompactSpace Z] (f : Z → OrbitSurface Gamma) (hf : IsEmbedding f) :
    ∃ n : ℕ, ∃ F : Z → WindowGluing Gamma (Metric.closedBall UpperHalfPlane.I (n : ℝ)) n,
      IsEmbedding F ∧ ∀ z, (closedBallWindowHomeomorph Gamma n (F z)).val = f z := by
  obtain ⟨n, F, hF, he⟩ := exists_compact_map_lift Gamma f hf.continuous
  refine ⟨n, F, ?_, he⟩
  have hcomp : (fun q => (closedBallWindowHomeomorph Gamma n q).val) ∘ F = f := funext he
  apply IsEmbedding.of_comp hF
    (continuous_subtype_val.comp (closedBallWindowHomeomorph Gamma n).continuous)
  exact hcomp.symm ▸ hf

end WP.V5.Local.ConformalWitness.CompactTopology
