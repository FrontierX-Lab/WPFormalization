import Papers.WP.Proof.AlgebraicGeometry.ActualPencilNodalChart

/-! Spread a nodal fibre over a rational base point to an open neighbourhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable
open WP.AlgebraicGeometry.UniversalSmoothing
  WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad


variable {S X T : Scheme.{0}} (f : X ⟶ S)

/-- The union of all actual étale charts with nodal field fibres is open. -/
def nodalChartLocus : X.Opens := by
  refine ⟨{ x | ∃ (Z : Scheme.{0}) (j : Z ⟶ X) (z : Z), j z = x ∧ Etale j ∧
    HasActualNodalFieldFibres (j ≫ f) }, ?_⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨Z, j, z, hz, hj, hn⟩
  apply Filter.mem_of_superset (j.isOpenMap.isOpen_range.mem_nhds (show x ∈ Set.range j from
    ⟨z, hz⟩))
  rintro _ ⟨y, rfl⟩
  exact ⟨Z, j, y, rfl, hj, hn⟩

theorem nodal_on_chart_locus [LocallyOfFiniteType f] (v : T ⟶ S)
    (h : ∀ x : ↥(pullback f v), pullback.fst f v x ∈ nodalChartLocus f) :
    HasActualNodalFieldFibres (pullback.snd f v) := by
  apply actualNodalFieldFibres_of_pointwiseEtaleCharts
  intro x
  obtain ⟨Z, j, z, hz, hj, hn⟩ := h x
  obtain ⟨w, _, hw⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := j) (g := pullback.fst f v) z x hz
  let e := pullbackRightPullbackFstIso f v j
  let a := pullback.snd j (pullback.fst f v)
  refine ⟨_, e.inv ≫ a, e.hom w, ?_, inferInstance, ?_⟩
  · rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]
    exact hw
  have he : e.hom ≫ pullback.snd (j ≫ f) v = a ≫ pullback.snd f v :=
    pullbackRightPullbackFstIso_hom_snd f v j
  rw [Category.assoc, ← he, Iso.inv_hom_id_assoc]
  intro L _ r
  let H := (IsPullback.of_hasPullback (pullback.snd (j ≫ f) v) r).paste_horiz
    (IsPullback.of_hasPullback (j ≫ f) v)
  exact atWorstNodal_transport H.isoPullback.symm _ H.isoPullback_inv_snd (hn L (r ≫ v))

/-- Any test map into the open of fibres entirely covered by actual nodal
charts pulls the family back to one with only nodal field fibres. -/
theorem nodal_on_open [IsProper f] (v : T ⟶ S)
    (h : ∀ t : T, v t ∈ actualProperFibreContainedOpen f (nodalChartLocus f)) :
    HasActualNodalFieldFibres (pullback.snd f v) := by
  apply nodal_on_chart_locus
  intro x
  exact (mem_actualProperFibreContainedOpen f _ _).mp (h (pullback.snd f v x))
    (pullback.fst f v x) (congrArg (fun g => g x) (pullback.condition (f := f) (g := v)))

variable {K R : Type} [Field K] [CommRing R]
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    {b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)}
    (u : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (hb : b ≫ u = 𝟙 _)

include hb in
/-- A proper flat finitely presented family with a nodal rational fibre
has a genuine open neighbourhood with nodal fibres over every field. -/
theorem nodal_open (hn : AtWorstNodal (pullback.snd p b)) :
    ∃ U : (Spec (CommRingCat.of R)).Opens, b (IsLocalRing.closedPoint K) ∈ U ∧
      HasActualNodalFieldFibres (pullback.snd p U.ι) := by
  let U := actualProperFibreContainedOpen p (nodalChartLocus p)
  exact ⟨U, (mem_actualProperFibreContainedOpen p _ _).mpr
    (nodal_chart_at_rational_fibre p u hb hn), nodal_on_open p U.ι (fun t => t.property)⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
