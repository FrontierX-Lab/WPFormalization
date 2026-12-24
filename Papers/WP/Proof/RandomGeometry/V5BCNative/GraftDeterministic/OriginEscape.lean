import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawOriginKleinLocalOrders

/-! The fixed marked plane supports the actual decorated atlases of all
finite completions, giving the original infinite label-escape realization. -/
noncomputable section
open scoped UpperHalfPlane
namespace WP.V5.Brownian.BC.GraftDeterministic
open Common VertexRoot FirstCut HeadBlob DecorationPath StarPrefixCarrier
open StarFiniteCompletion FiniteChainCompletion StarInfiniteBarrier CyclicReroot
open WP.V5.Brownian.BC.Geometry GraftRealizationProposal

private theorem finiteForest_graft_vertices (d : FiniteForestSeed) :
    Finite (GraftVertex (finiteGraftedData d)) := by
  let (p : BlackPort d.1) : Finite (RealChildVertex (finiteChildCode (d.2.2 p))) := by
    let : Fintype (Vertex (finiteChildCode (d.2.2 p))) := actualFiniteVertex_fintype (d.2.2 p)
    exact Finite.of_injective Subtype.val Subtype.val_injective
  change Finite (InteriorIndex d.1 ⊕
    (Σ p : BlackPort d.1, RealChildVertex (finiteChildCode (d.2.2 p))))
  infer_instance

/-- The original marked root stays a uniform distance level above the
actual negative spine labels in all of its genuine finite completions. -/
theorem exists_uniformOriginSiteLowerBound (d : InfiniteStarSeed)
    (hb : BlobPatchCell d.1 d.2.1.1)
    (ho : ∀ j : OtherPort d.1 d.2.2.1,
      StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2) :
    ∃ C : ℝ, UniformOriginSiteLowerBound d C := by
  have hP (h : ℕ) : ValidCode (patchCode (completionGraftedData d h)) := strict_free _ _ _ hb.1
  have hC (h : ℕ) (p : BlackPort d.1) : ValidCode ((completionGraftedData d h).children p) := by
    rw [completion_child_eq d (completion (halfSpineGeometry d.2.2.2.2) h) p]
    exact strict_free _ _ _ (actual_all_completion_children_strict d ho h p)
  apply exists_uniformOriginSiteLowerBound_of_support d hP hC
  intro h a B hB
  let t := completion (halfSpineGeometry d.2.2.2.2) h
  let g := completionGraftedData d h
  let df := finiteSeed d t
  have hg : g = finiteGraftedData df := starData_finite d t
  have hdf : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi/2) (df.2.2 p).1 (df.2.2 p).2 :=
    actual_all_completion_children_strict d ho h
  let G := graftMetricRegularity_of_patch g hb.2.2
  let : Finite (GraftVertex g) := hg.symm ▸ finiteForest_graft_vertices df
  have hProper : ProperSpace (GraftedSurface g G) := graftFinite_proper g (hP h) (hC h) G
  have hOrder : GraftOriginSideOrder g := by
    rw [hg]
    apply finiteGraft_origin_side_order df hb hdf
    · exact strict_free _ _ _ hb.1
    · exact fun p => strict_free _ _ _ (hdf p)
  exact graftOriginKleinWeight_le_marked_plane g (hP h) (hC h) G hProper hOrder a B hB

/-- The original escaping labels yield the full deterministic
realization of the unchanged infinite graft. -/
theorem actual_grafted_deterministic_realization (d : InfiniteStarSeed)
    (hb : BlobPatchCell d.1 d.2.1.1)
    (ho : ∀ j : OtherPort d.1 d.2.2.1,
      StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2)
    (hEscape : ∀ M : ℝ, ∃ k : ℕ, trajectoryLabel d.2.2.2.2.val k < M) :
    Nonempty (GraftDevelopingRealization (infiniteGraftedData d)) := by
  obtain ⟨C,h⟩ := exists_uniformOriginSiteLowerBound d hb ho
  exact graftInfiniteStar_realization_of_uniform_origin d hb ho hEscape C h

end WP.V5.Brownian.BC.GraftDeterministic
