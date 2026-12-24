import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPHyperbolicDevelopingVolume

/-! The actual chart area is locally finite. A finite area bound near the
mark then gives a finite total on the punctured surface. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Set MeasureTheory
open scoped ENNReal UpperHalfPlane

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The actual normalized upper-half-plane measures on the local
developing charts give a locally finite measure on the surface. -/
theorem actualWPHyperbolicDevelopingArea_locallyFinite
    (μ : Measure X)
    (hCover : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℍ,
      x ∈ e.source ∧ μ.restrict e.source = actualWPHyperbolicDevelopingVolume e) :
    IsLocallyFiniteMeasure μ := by
  constructor
  intro x
  obtain ⟨e, hx, hArea⟩ := hCover x
  obtain ⟨U, hxU, hU, hVol⟩ := (volume : Measure ℍ).exists_isOpen_measure_lt_top (e x)
  let W := e.source ∩ e ⁻¹' U
  have hW : IsOpen W := e.isOpen_inter_preimage hU
  have hSource : W ⊆ e.source := inter_subset_left
  have hImage : e '' W ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy.2
  have hMass := congrArg (fun ν : Measure X => ν W) hArea
  rw [Measure.restrict_apply hW.measurableSet, inter_eq_left.mpr hSource,
    actualWPHyperbolicDevelopingVolume_apply e hW.measurableSet,
    inter_eq_left.mpr hSource] at hMass
  refine ⟨W, hW.mem_nhds ⟨hx, hxU⟩, ?_⟩
  rw [hMass]
  exact (measure_mono hImage).trans_lt hVol

/-- A finite area bound on a puncture neighborhood and compactness of
its complement give the finiteness needed for total area convergence. -/
theorem actualWPHyperbolicDevelopingArea_finite
    (μ : Measure X)
    (hCover : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℍ,
      x ∈ e.source ∧ μ.restrict e.source = actualWPHyperbolicDevelopingVolume e)
    {R : Set X} (hK : IsCompact Rᶜ) (hR : μ R < ⊤) :
    IsFiniteMeasure μ := by
  let : IsLocallyFiniteMeasure μ := actualWPHyperbolicDevelopingArea_locallyFinite μ hCover
  have hComp : μ Rᶜ < ⊤ := hK.measure_lt_top
  constructor
  calc
    μ univ = μ (R ∪ Rᶜ) := by rw [union_compl_self]
    _ ≤ μ R + μ Rᶜ := measure_union_le _ _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hR, hComp⟩

end WP.V5.GenuineChildCut
