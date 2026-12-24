import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCutClosing
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicProperArcLength
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSurgery

/-! Count the actual physical boundary circles met by the surviving
proper arcs, in the same metric and length normalization as Step 2. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory Metric unitInterval
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge

/-- The actual physical component met by one of the two endpoints. -/
def properArcBoundaryComponent
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (a : C(I, Space Γ C)) (ha : smoothProperArc Γ C a)
    (i : Fin 2) : ConnectedComponents (boundary Γ C) :=
  if i = 0 then
    ConnectedComponents.mk ⟨a 0, ⟨subset_closure (a 0).property, ha.2.1⟩⟩
  else
    ConnectedComponents.mk ⟨a 1, ⟨subset_closure (a 1).property, ha.2.2.1⟩⟩

/-- The finite family of physical circles incident to the given proper
arcs. A circle met by several endpoints is counted once. -/
def properArcActiveCuffs
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) {ι : Type*} [Fintype ι] (a : ι → C(I, Space Γ C))
    (ha : ∀ i, smoothProperArc Γ C (a i)) :
    Finset (ConnectedComponents (boundary Γ C)) := by
  classical
  exact Finset.univ.image
    (fun p : ι × Fin 2 => properArcBoundaryComponent Γ C (a p.1) (ha p.1) p.2)

/-- From the proved two-distance criterion for each surviving arc, the
sum of the half-lengths of the original physical circles it meets is
at most `δ / (2*w)` times the actual old interior interface length. -/
theorem finiteCut_active_cuff_half_total_le_of_arc_exits
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (δ : ℝ) (hδ : 0 < δ)
    (hShort : ∀ k : ConnectedComponents (boundary (pieceGroup Δ F z) (pieceDomain Δ F z)),
      finiteCutBoundaryPeriod Δ F hs hd z hz k ≤ δ)
    {ι : Type*} [Fintype ι] :
    let Γ := pieceGroup Δ F z
    let C := pieceDomain Δ F z
    let w := cutClosingCollarWidth δ
    ∀ (D : Set (Space Γ C)), relativeCutLength Γ C D ≠ ⊤ →
    ∀ (a : ι → C(I, Space Γ C)) (ha : ∀ i, smoothProperArc Γ C (a i)),
      (∀ i, range (a i) ⊆ frontier D) →
      Pairwise (fun i j => Disjoint (range (a i)) (range (a j))) →
      (∀ i, ∃ t : I, w ≤ dist (a i 0) (a i t) ∧ w ≤ dist (a i t) (a i 1)) →
      ∑ k ∈ properArcActiveCuffs Γ C a ha, finiteCutBoundaryPeriod Δ F hs hd z hz k / 2 ≤
        δ / (2 * w) * (relativeCutLength Γ C D).toReal := by
  classical
  intro Γ C w D hLfin a ha hFront hPair hExit
  let ν : Measure (Space Γ C) := Measure.hausdorffMeasure 1
  let R := relativeInterior Γ C
  let S (i : ι) := range (a i) ∩ R
  have hw : 0 < w :=
    Real.arsinh_pos_iff.mpr (one_div_pos.mpr (Real.sinh_pos_iff.mpr (by positivity)))
  have hS (i : ι) : S i ⊆ frontier D ∩ R := inter_subset_inter_left R (hFront i)
  have hFinite (i : ι) : ν (S i) ≠ ⊤ :=
    ne_top_of_le_ne_top hLfin (measure_mono (hS i))
  have hArc (i : ι) : 2 * w ≤ (ν (S i)).toReal := by
    have h := proper_arc_interior_length_ge_twice_of_collar_exit Γ C (a i) (ha i)
      hw.le (hExit i)
    have h' := ENNReal.toReal_mono (hFinite i) h
    simpa only [ENNReal.toReal_ofReal (mul_nonneg zero_le_two hw.le)] using h'
  have hR : IsOpen R := isOpen_interior.preimage continuous_subtype_val
  have hSm (i : ι) : MeasurableSet (S i) :=
    (isCompact_range (a i).continuous).isClosed.measurableSet.inter hR.measurableSet
  have hDisj : PairwiseDisjoint (↑(Finset.univ : Finset ι)) S := by
    intro i _ j _ hne
    exact (hPair hne).mono inter_subset_left inter_subset_left
  have hMeasure : ∑ i, ν (S i) ≤ relativeCutLength Γ C D := by
    rw [← measure_biUnion_finset hDisj (fun i _ => hSm i)]
    exact measure_mono (iUnion₂_subset (fun i _ => hS i))
  have hSum : ∑ i, (ν (S i)).toReal ≤ (relativeCutLength Γ C D).toReal := by
    rw [← ENNReal.toReal_sum (fun i _ => hFinite i)]
    exact ENNReal.toReal_mono hLfin hMeasure
  let J := properArcActiveCuffs Γ C a ha
  let kOf : ι × Fin 2 → ConnectedComponents (boundary Γ C) :=
    fun p => properArcBoundaryComponent Γ C (a p.1) (ha p.1) p.2
  have hJ : J = Finset.univ.image kOf := rfl
  let E : ι × Fin 2 → J := fun p =>
    ⟨kOf p, by
      rw [hJ]
      exact Finset.mem_image_of_mem kOf (Finset.mem_univ p)⟩
  have hE : Function.Surjective E := by
    intro j
    have hj : j.val ∈ Finset.univ.image kOf := j.property
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hj
    exact ⟨p, Subtype.ext hp⟩
  have h := collar_strip_budget E hE (fun i => (ν (S i)).toReal)
    (fun k => finiteCutBoundaryPeriod Δ F hs hd z hz k.val / 2) hw hδ.le hArc
    (fun k => by linarith [hShort k.val]) hSum
  change ∑ k ∈ J, finiteCutBoundaryPeriod Δ F hs hd z hz k / 2 ≤ _
  rw [← Finset.sum_attach J, Finset.attach_eq_univ]
  exact h

end WP.Spectral.RelativeGeodesic
