import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Connected.LocallyPathConnected

noncomputable section
universe u
namespace WP.V5.Stage1.CarrierComponents.Classical
open _root_.Topology Set Metric

/-- Local path connectedness of the actual CW space. The weak topology
detects closedness on every closed cell. The inverse image of an open-set
path component is open in each characteristic ball, by convex local balls. -/
theorem cw_locallyPathConnected (X : Type u) [TopologicalSpace X] [T2Space X]
    (K : CWComplex (Set.univ : Set X)) : LocallyPathConnectedSpace X := by
  let _ : CWComplex (univ : Set X) := K
  apply locallyPathConnectedSpace_iff_isOpen_pathComponentIn.mpr
  intro x U hU
  apply isClosed_compl_iff.mp
  apply (CWComplex.closed (univ : Set X) _ (subset_univ _)).mpr
  intro n c
  let B := closedBall (0 : Fin n → ℝ) 1
  let e : (Fin n → ℝ) → X := K.map n c
  let f : B → X := fun q => e q.val
  have he : ContinuousOn e B := K.continuousOn n c
  have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp he
  have hPreimage : IsOpen (f ⁻¹' pathComponentIn U x) := by
    apply Metric.isOpen_iff.mpr
    intro q hq
    have hqU : q ∈ f ⁻¹' U := by
      change f q ∈ U
      exact pathComponentIn_subset (show f q ∈ pathComponentIn U x from hq)
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (hU.preimage hf) q hqU
    refine ⟨r,hr,?_⟩
    intro z hz
    let D := B ∩ ball (q : Fin n → ℝ) r
    have hqD : (q : Fin n → ℝ) ∈ D := ⟨q.property,mem_ball_self hr⟩
    have hzD : (z : Fin n → ℝ) ∈ D := ⟨z.property,hz⟩
    have hD : IsPathConnected D :=
      ((convex_closedBall _ _).inter (convex_ball _ _)).isPathConnected ⟨q,hqD⟩
    have hmap : e '' D ⊆ U := by
      rintro _ ⟨a,ha,rfl⟩
      exact hball (show (⟨a,ha.1⟩ : B) ∈ ball q r from ha.2)
    have hJoined := hD.joinedIn (q : Fin n → ℝ) hqD (z : Fin n → ℝ) hzD
    exact hq.trans ((hJoined.map (he.mono inter_subset_left)).mono hmap)
  have hClosed : IsClosed (f ⁻¹' (pathComponentIn U x)ᶜ) := by
    rw [preimage_compl]
    exact hPreimage.isClosed_compl
  have hCompact : IsCompact B := isCompact_closedBall _ _
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hCompact
  have hRange : range f = CWComplex.closedCell n c := by
    ext y
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨q.val,q.property,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨⟨q,hq⟩,rfl⟩
  rw [← hRange, ← image_preimage_eq_inter_range]
  exact (hClosed.isCompact.image hf).isClosed

end WP.V5.Stage1.CarrierComponents.Classical
