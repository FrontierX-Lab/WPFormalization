import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteContourChains
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Topology ENNReal

namespace WP.V5.Brownian.TangentCoding

abbrev MarkedContourPaths (T : ℝ) := (C(ℝ,ℝ) × C(ℝ,ℝ)) × (ContourTime T × ContourTime T)

private def leftChain (T : ℝ) (l r : FiniteContourChainShape) :
    MarkedContourPaths T × FiniteContourChainWitness T (.concat l r) →
      MarkedContourPaths T × FiniteContourChainWitness T l :=
  fun p => ((p.1.1,p.1.2.1,p.2.1),p.2.2.1)

private def rightChain (T : ℝ) (l r : FiniteContourChainShape) :
    MarkedContourPaths T × FiniteContourChainWitness T (.concat l r) →
      MarkedContourPaths T × FiniteContourChainWitness T r :=
  fun p => ((p.1.1,p.2.1,p.1.2.2),p.2.2.2)

private def reverseChain (T : ℝ) (l : FiniteContourChainShape) :
    MarkedContourPaths T × FiniteContourChainWitness T (.reverse l) →
      MarkedContourPaths T × FiniteContourChainWitness T l :=
  fun p => ((p.1.1,p.1.2.2,p.1.2.1),p.2)

private theorem continuous_leftChain (T : ℝ) (l r : FiniteContourChainShape) :
    Continuous (leftChain T l r) := by
  unfold leftChain
  change Continuous (fun p : MarkedContourPaths T × (ContourTime T × FiniteContourChainWitness T l ×
    FiniteContourChainWitness T r) => (((p.1.1,p.1.2.1,p.2.1),p.2.2.1) :
      MarkedContourPaths T × FiniteContourChainWitness T l))
  fun_prop

private theorem continuous_rightChain (T : ℝ) (l r : FiniteContourChainShape) :
    Continuous (rightChain T l r) := by
  unfold rightChain
  change Continuous (fun p : MarkedContourPaths T × (ContourTime T × FiniteContourChainWitness T l ×
    FiniteContourChainWitness T r) => (((p.1.1,p.2.1,p.1.2.2),p.2.2.2) :
      MarkedContourPaths T × FiniteContourChainWitness T r))
  fun_prop

private theorem continuous_reverseChain (T : ℝ) (l : FiniteContourChainShape) :
    Continuous (reverseChain T l) := by
  unfold reverseChain
  change Continuous (fun p : MarkedContourPaths T × FiniteContourChainWitness T l =>
    ((p.1.1,p.1.2.2,p.1.2.1),p.2))
  fun_prop

private theorem isClosed_finiteContourChainValid (T : ℝ) (q : FiniteContourChainShape) :
    IsClosed {p : MarkedContourPaths T × FiniteContourChainWitness T q |
      finiteContourChainValid T p.1.1.1 q p.1.2.1 p.1.2.2 p.2} := by
  induction q with
  | point =>
    change IsClosed {p : MarkedContourPaths T × Unit | p.1.2.1 = p.1.2.2}
    exact isClosed_eq (by fun_prop) (by fun_prop)
  | tree =>
    have h : Continuous (fun p : MarkedContourPaths T × Unit => (p.1.1.1,p.1.2.1,p.1.2.2)) := by fun_prop
    exact (isClosed_finiteTreeSame T).preimage h
  | label =>
    change IsClosed (univ : Set (MarkedContourPaths T × Unit))
    exact isClosed_univ
  | concat l r hL hR =>
    exact (hL.preimage (continuous_leftChain T l r)).inter (hR.preimage (continuous_rightChain T l r))
  | reverse l h => exact h.preimage (continuous_reverseChain T l)

private theorem continuous_finiteContourChainWeight (T : ℝ) (q : FiniteContourChainShape) :
    Continuous (fun p : MarkedContourPaths T × FiniteContourChainWitness T q =>
      finiteContourChainWeight T p.1.1.2 q p.1.2.1 p.1.2.2 p.2) := by
  induction q with
  | point | tree => exact continuous_const
  | label =>
    have h : Continuous (fun p : MarkedContourPaths T × Unit => (p.1.1.2,p.1.2.1,p.1.2.2)) := by fun_prop
    exact (continuous_circleLabelCost T).comp h
  | concat l r hL hR =>
    exact (hL.comp (continuous_leftChain T l r)).add (hR.comp (continuous_rightChain T l r))
  | reverse l h => exact h.comp (continuous_reverseChain T l)

/-- For a fixed original finite shape, bounded-cost chains are a closed
condition in both paths and both marked contour endpoints. -/
theorem isClosed_contour_chain_sublevel (T : ℝ) (q : FiniteContourChainShape) (a : ℝ) :
    IsClosed {p : MarkedContourPaths T | ∃ w : FiniteContourChainWitness T q,
      finiteContourChainValid T p.1.1 q p.2.1 p.2.2 w ∧
      finiteContourChainWeight T p.1.2 q p.2.1 p.2.2 w ≤ a} := by
  let S := {p : MarkedContourPaths T × FiniteContourChainWitness T q |
    finiteContourChainValid T p.1.1.1 q p.1.2.1 p.1.2.2 p.2 ∧
    finiteContourChainWeight T p.1.1.2 q p.1.2.1 p.1.2.2 p.2 ≤ a}
  have hs : IsClosed S := (isClosed_finiteContourChainValid T q).inter
    (isClosed_le (continuous_finiteContourChainWeight T q) continuous_const)
  have he : {p : MarkedContourPaths T | ∃ w : FiniteContourChainWitness T q,
      finiteContourChainValid T p.1.1 q p.2.1 p.2.2 w ∧
      finiteContourChainWeight T p.1.2 q p.2.1 p.2.2 w ≤ a} = Prod.fst '' S := by
    ext p
    constructor
    · rintro ⟨w,h⟩
      exact ⟨(p,w),h,rfl⟩
    · rintro ⟨⟨p,w⟩,h,rfl⟩
      exact ⟨w,h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hs

private theorem contour_chain_lt_iff (T : ℝ) (p : MarkedContourPaths T) (a : ℝ≥0∞) :
    chainEDistance (finiteTreeSame T p.1.1) (finiteCost T p.1.2) p.2.1 p.2.2 < a ↔
    ∃ (q : FiniteContourChainShape) (b : ℚ), ENNReal.ofReal (b : ℝ) < a ∧
      ∃ w : FiniteContourChainWitness T q,
        finiteContourChainValid T p.1.1 q p.2.1 p.2.2 w ∧
        finiteContourChainWeight T p.1.2 q p.2.1 p.2.2 w ≤ b := by
  constructor
  · intro h
    rw [chainEDistance, iInf_lt_iff] at h
    obtain ⟨d, hd⟩ := h
    rw [iInf_lt_iff] at hd
    obtain ⟨hChain, hlt⟩ := hd
    obtain ⟨q,w,hValid,hCost⟩ := valid_of_finiteContourChain T p.1.1 p.1.2 hChain
    let v := finiteContourChainWeight T p.1.2 q p.2.1 p.2.2 w
    have hv : 0 ≤ v := finiteContourChainWeight_nonneg T p.1.2 q p.2.1 p.2.2 w
    by_cases ha : a = ⊤
    · obtain ⟨b,hb⟩ := exists_rat_gt v
      exact ⟨q,b,ha.symm ▸ ENNReal.ofReal_lt_top, w,hValid,hb.le⟩
    · rw [hCost] at hlt
      have hV := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ha).mpr hlt
      rw [ENNReal.toReal_ofReal hv] at hV
      obtain ⟨b,hb,hba⟩ := exists_rat_btwn hV
      have hPos := hv.trans_lt hb
      have hlt' : ENNReal.ofReal (b : ℝ) < a := by
        apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ha).mp
        rwa [ENNReal.toReal_ofReal hPos.le]
      exact ⟨q,b,hlt',w,hValid,hb.le⟩
  · rintro ⟨q,b,hba,w,hw,hCost⟩
    have h := chainEDistance_le _ _ (finiteContourChain_of_valid T p.1.1 p.1.2 q p.2.1 p.2.2 w hw)
    exact (h.trans (ENNReal.ofReal_le_ofReal hCost)).trans_lt hba

/-- The full original quotient-chain distance is jointly Borel, including
all exact zero-cost tree identifications and all finite chains. -/
theorem measurable_marked_contour_chainEDistance (T : ℝ) :
    Measurable (fun p : MarkedContourPaths T =>
      chainEDistance (finiteTreeSame T p.1.1) (finiteCost T p.1.2) p.2.1 p.2.2) := by
  apply measurable_of_Iio
  intro a
  let S (q : FiniteContourChainShape) (b : ℚ) := {p : MarkedContourPaths T |
    ∃ w : FiniteContourChainWitness T q,
      finiteContourChainValid T p.1.1 q p.2.1 p.2.2 w ∧
      finiteContourChainWeight T p.1.2 q p.2.1 p.2.2 w ≤ b}
  have he : (fun p : MarkedContourPaths T =>
      chainEDistance (finiteTreeSame T p.1.1) (finiteCost T p.1.2) p.2.1 p.2.2) ⁻¹' Iio a =
      ⋃ (q : FiniteContourChainShape) (b : ℚ) (_h : ENNReal.ofReal (b : ℝ) < a), S q b := by
    ext p
    simp only [mem_preimage,mem_Iio,mem_iUnion,S,mem_ofPred_eq,exists_prop]
    exact contour_chain_lt_iff T p a
  rw [he]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun b =>
    MeasurableSet.iUnion fun _ => (isClosed_contour_chain_sublevel T q b).measurableSet

/-- In particular, both marked points in the original compact contour
carrier have a jointly Borel actual metric distance. -/
theorem measurable_marked_contour_distance (T : ℝ) :
    Measurable (fun p : MarkedContourPaths T =>
      @dist (FiniteCodeSpace T p.1.1 p.1.2)
        (instMetricSpaceCodeQuotient (finiteTreeSame T p.1.1) (finiteCost T p.1.2)
          (fun _ _ => ENNReal.ofReal_ne_top)).toDist
        (finiteCodeProjection T p.1.1 p.1.2 p.2.1) (finiteCodeProjection T p.1.1 p.1.2 p.2.2)) :=
  ENNReal.measurable_toReal.comp (measurable_marked_contour_chainEDistance T)

end WP.V5.Brownian.TangentCoding
