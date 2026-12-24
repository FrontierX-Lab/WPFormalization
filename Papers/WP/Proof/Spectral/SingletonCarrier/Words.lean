import Papers.WP.Proof.Local.CyclicCosets.ClassDictionary
import Papers.WP.Proof.Local.WordClusters.WordCoverage
import Papers.WP.Proof.Local.SupportCosets.Reference

/-! Actual singleton primitive input for the normalized carrier. The word
is its literal oriented deck element and the root multiplicity is exactly1,
proved from this genuine primitive axis, not supplied by a catalogue field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Stage1.SingletonCarrier
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.CyclicCosets
variable (B:BorderedGeometry.{u,v}) (h:DeckRegularity B.surface) (gamma:B.curves.Primitive)

/-- The actual singleton word attached to the original primitive axis. -/
def singleWord : Finset PSL2:={((sourceCurveAxis B.surface B.curves h gamma).deck:PSL2)}

/-- Genuine root data with the very same primitive axis and period. -/
def singleRoots : WordRootFamily (sourceGroup B.surface h) (singleWord B h gamma) :=
  fun w=>{
    root:=sourceCurveAxis B.surface B.curves h gamma
    multiplicity:=1
    multiplicity_pos:=by decide
    power_eq:=by
      rw [pow_one]
      have hw: w.val∈singleWord B h gamma := (Finset.mem_filter.mp w.property).1
      exact (Finset.mem_singleton.mp hw).symm }

/-- Its actual axial-word index, not an assumed nonempty finite family. -/
def singleAxialWord : axialWords (singleWord B h gamma) :=
  ⟨((sourceCurveAxis B.surface B.curves h gamma).deck:PSL2),by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_singleton_self _,?_⟩
    exact ⟨(sourceCurveAxis B.surface B.curves h gamma).axis,
      (sourceCurveAxis B.surface B.curves h gamma).isometry,
      (sourceCurveAxis B.surface B.curves h gamma).period,
      (sourceCurveAxis B.surface B.curves h gamma).period_pos,
      (sourceCurveAxis B.surface B.curves h gamma).translates⟩⟩

theorem singleClosedWordClass (hc:B.surface.domain=univ)
    (w:axialWords (singleWord B h gamma)) :
    closedWordClass B.surface hc h B.curves (singleWord B h gamma) (singleRoots B h gamma) w=gamma :=
  sourceCurveAxis_class B.surface hc h B.curves gamma

/-- The complete actual closed-word catalogue is exactly the original class. -/
theorem singleCatalogue (hc:B.surface.domain=univ) :
    catalog B hc h (singleWord B h gamma) (singleRoots B h gamma)={gamma} := by
  change closedWordCatalog B.surface hc h B.curves (singleWord B h gamma) (singleRoots B h gamma)=_
  apply Finset.eq_singleton_iff_unique_mem.mpr
  constructor
  · exact Finset.mem_image.mpr ⟨singleAxialWord B h gamma,Finset.mem_univ _,
      singleClosedWordClass B h gamma hc _⟩
  · intro delta hd
    obtain ⟨w,_hw,he⟩:=Finset.mem_image.mp hd
    exact he.symm.trans (singleClosedWordClass B h gamma hc w)

/-- The actual unique word's connected trace cluster also has precisely
that singleton catalogue, derived from membership and the original catalogue. -/
theorem singleClusterCurves (hc:B.surface.domain=univ) :
    clusterCurves B hc h (singleWord B h gamma) (singleRoots B h gamma)
      (wordCluster B hc h (singleWord B h gamma) (singleRoots B h gamma) (singleAxialWord B h gamma))={gamma} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  constructor
  · have hm:=wordClass_mem_cluster B hc h (singleWord B h gamma) (singleRoots B h gamma)
      (singleAxialWord B h gamma)
    rwa [singleClosedWordClass] at hm
  · intro delta hd
    obtain ⟨i,_hi,he⟩:=Finset.mem_image.mp hd
    have hmem:catalogCurve B hc h (singleWord B h gamma) (singleRoots B h gamma) i∈
        catalog B hc h (singleWord B h gamma) (singleRoots B h gamma):=
      ((catalog B hc h (singleWord B h gamma) (singleRoots B h gamma)).equivFin.symm i).property
    rw [singleCatalogue] at hmem
    exact he.symm.trans (Finset.mem_singleton.mp hmem)

/-- The nonsimple original class gives an actual nonannular support cluster.
No support geometry, FullFilling or estimate is part of this constructed code. -/
def singleSupportCluster (hc:B.surface.domain=univ) (hns:¬SimpleTrace B gamma) :
    SupportCluster B hc h (singleWord B h gamma) (singleRoots B h gamma) :=
  ⟨wordCluster B hc h (singleWord B h gamma) (singleRoots B h gamma) (singleAxialWord B h gamma),
    Or.inr ⟨gamma,by rw [singleClusterCurves];simp,hns⟩⟩

theorem singleSupportCluster_curves (hc:B.surface.domain=univ) (hns:¬SimpleTrace B gamma) :
    clusterCurves B hc h (singleWord B h gamma) (singleRoots B h gamma)
      (singleSupportCluster B h gamma hc hns).val={gamma} :=
  singleClusterCurves B h gamma hc

end WP.V5.Stage1.SingletonCarrier
