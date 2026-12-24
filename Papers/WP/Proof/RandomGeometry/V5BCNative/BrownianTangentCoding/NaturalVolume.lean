import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.OriginalCodes

/-! The exact volume measures and rooted bundles on the two coding quotients.
For the plane the geometric input is boundedness of time preimages of
rooted balls, the property established in the Curien–Le Gall construction.
Properness and local finiteness then follow from the original projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ENNReal NNReal Topology

namespace WP.V5.Brownian.TangentCoding

open Set Metric MeasureTheory WP.V5.MeasuredGeometry

def finiteCodeVolume (T : ℝ) (hT : 0≤T) (e z : ℝ → ℝ) : Measure (FiniteCodeSpace T e z) :=
  ((volume : Measure ℝ).restrict (Icc 0 T)).map (realFiniteCodeProjection T hT e z)

def planeCodeVolume (X z : ℝ → ℝ) : Measure (PlaneCodeSpace X z) :=
  (volume : Measure ℝ).map (planeCodeProjection X z)

theorem finiteCodeVolume_univ (T : ℝ) (hT : 0≤T) (e z : ℝ → ℝ) (hz : Continuous z) :
    finiteCodeVolume T hT e z univ = ENNReal.ofReal T := by
  rw [finiteCodeVolume,Measure.map_apply
    (continuous_realFiniteCodeProjection T hT e z hz).measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc,sub_zero]

/-- The finite excursion quotient is compact and its natural measure has
mass exactly the duration; it needs no classical regularity field. -/
def finiteCodePointedMeasured (T : ℝ) (hT : 0≤T) (e z : ℝ → ℝ) (hz : Continuous z) :
    CompactPointedMeasured where
  Carrier := FiniteCodeSpace T e z
  metric := inferInstance
  measurable := inferInstance
  borel := inferInstance
  root := realFiniteCodeProjection T hT e z 0
  measure := finiteCodeVolume T hT e z
  compact := by
    let _ : CompactSpace (Icc (0:ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
    have h := isCompact_univ.image (continuous_finiteCodeProjection T e z hz)
    rw [image_univ,(finiteCodeProjection_surjective T e z).range_eq] at h
    exact isCompact_univ_iff.mp h
  finite := ⟨(finiteCodeVolume_univ T hT e z hz).trans_lt ENNReal.ofReal_lt_top⟩

theorem realFiniteCodeProjection_onto (T : ℝ) (hT : 0≤T) (e z : ℝ → ℝ)
    (x : FiniteCodeSpace T e z) :
    ∃ t ∈ Icc 0 T, realFiniteCodeProjection T hT e z t = x := by
  obtain ⟨t,ht⟩ := finiteCodeProjection_surjective T e z x
  exact ⟨t,t.property,by simpa only [realFiniteCodeProjection,clampedFiniteTime_mem] using ht⟩

/-- A bounded time preimage of every rooted ball also bounds the time
preimage of a ball of arbitrary center in the same actual quotient. -/
private theorem bounded_planeCodeProjection_preimage
    (X z : ℝ → ℝ)
    (hEscape : ∀ r : ℝ, Bornology.IsBounded
      (planeCodeProjection X z ⁻¹' closedBall (planeCodeProjection X z 0) r))
    (x : PlaneCodeSpace X z) (r : ℝ) :
    Bornology.IsBounded (planeCodeProjection X z ⁻¹' closedBall x r) := by
  apply (hEscape (r+dist x (planeCodeProjection X z 0))).subset
  intro t ht
  exact (dist_triangle _ x _).trans (add_le_add_left (mem_closedBall.mp ht) _)

/-- Projecting the original Lebesgue measure along the actual quotient map
gives a locally finite measure and a proper metric space. -/
def planeCodePointedMeasured (X z : ℝ → ℝ) (hz : Continuous z)
    (hEscape : ∀ r : ℝ, Bornology.IsBounded
      (planeCodeProjection X z ⁻¹' closedBall (planeCodeProjection X z 0) r)) :
    ProperPointedMeasured where
  Carrier := PlaneCodeSpace X z
  metric := inferInstance
  measurable := inferInstance
  borel := inferInstance
  root := planeCodeProjection X z 0
  measure := planeCodeVolume X z
  proper := by
    constructor
    intro x r
    have hBound := bounded_planeCodeProjection_preimage X z hEscape x r
    have hClosed := (isClosed_closedBall (x:=x) (ε:=r)).preimage (continuous_planeCodeProjection X z hz)
    have hComp := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hClosed,hBound⟩
    have h := hComp.image (continuous_planeCodeProjection X z hz)
    rwa [(planeCodeProjection_surjective X z).image_preimage] at h
  locallyFinite := by
    constructor
    intro x
    refine ⟨closedBall x 1,closedBall_mem_nhds x zero_lt_one,?_⟩
    rw [planeCodeVolume,Measure.map_apply (continuous_planeCodeProjection X z hz).measurable
      isClosed_closedBall.measurableSet]
    obtain ⟨R,hR⟩ := (bounded_planeCodeProjection_preimage X z hEscape x 1).subset_closedBall (0:ℝ)
    exact (measure_mono hR).trans_lt (isCompact_closedBall (0:ℝ) R).measure_lt_top

end WP.V5.Brownian.TangentCoding
