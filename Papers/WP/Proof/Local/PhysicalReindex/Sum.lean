import Papers.WP.Proof.Local.PhysicalReindex.Coset

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped Classical ENNReal
namespace WP.V5.Local.PhysicalReindex
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.CosetUnfolding WP.V5.Local.FixedTuple WP.V5.Local.SupportEvent
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.SupportCosets WP.V5.Local.FilledComponent
open WP.V5.Local.SupportEquivalence
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- Full fixed-PHYSICAL-support pointwise coset formula on the actual source.
Every ambient tuple is counted exactly once by the PROVED existence/uniqueness
of its genuine reference coset. No expected-value or statistical identity is
a premise. The original windows, full frame function, all arities and both
primitive orientations/parabolics are literal, including the zero physical
support contribution at j=0. -/
theorem physical_support_tuple_coset_sum (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (SP : SupportingPieceClassics B hc) (l : SL2Lift (sourceDeck B.surface))
    (s : SupportCluster B hc h W D) (R : ℝ) (j : ℕ)
    (x : PSL2) (f : (Fin j → PSL2) → ℝ≥0∞) :
    tupleSum (sourceGroup B.surface h) R j
      (ambientPhysicalTupleSubset B hc h SP (filledInterior B hc h W D SP s) j) f x=
      ∑' q : Deck (sourceGroup B.surface h) ⧸ referenceStabilizer B hc h W D SP s,
        tupleSum (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
          R j (ambientSupportSubset B hc h W D SP s j) f ((q.out : PSL2)⁻¹*x) := by
  let S := ambientPhysicalTupleSubset B hc h SP (filledInterior B hc h W D SP s) j
  let M (q : Deck (sourceGroup B.surface h) ⧸ referenceStabilizer B hc h W D SP s) :
      Set (PrimitiveDeckTuple (sourceGroup B.surface h) j) := {a | ∀ i,
        (q.out : PSL2)⁻¹*(a.val i : PSL2)*(q.out : PSL2) ∈
          subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)}
  let F (a : PrimitiveDeckTuple (sourceGroup B.surface h) j) : ℝ≥0∞ :=
    if a ∈ S then (windowFrames (sourceGroup B.surface h) R j a).indicator
      (fun y => f (readTuple (sourceGroup B.surface h) j y a)) x else 0
  symm
  calc
    _ = ∑' q : Deck (sourceGroup B.surface h) ⧸ referenceStabilizer B hc h W D SP s,
        ∑' a : PrimitiveDeckTuple (sourceGroup B.surface h) j, (M q).indicator F a := by
      apply tsum_congr
      intro q
      rw [physical_support_one_coset_sum B hc h W D SP s R j q.out x f]
      exact tsum_subtype (M q) F
    _ = ∑' a : PrimitiveDeckTuple (sourceGroup B.surface h) j,
        ∑' q : Deck (sourceGroup B.surface h) ⧸ referenceStabilizer B hc h W D SP s,
          (M q).indicator F a := ENNReal.tsum_comm
    _ = ∑' a : PrimitiveDeckTuple (sourceGroup B.surface h) j, F a := by
      apply tsum_congr
      intro a
      by_cases ha : a ∈ S
      · obtain ⟨q0,hq0,hUnique⟩ := ambient_physical_coset_exists_unique B hc h W D SP l s a ha
        have hz (q : Deck (sourceGroup B.surface h) ⧸ referenceStabilizer B hc h W D SP s)
            (hq : q≠q0) : (M q).indicator F a=0 := by
          apply Set.indicator_of_notMem
          intro hm
          exact hq (hUnique q hm)
        rw [tsum_eq_single q0 hz]
        have hq0' : a ∈ M q0 := hq0
        exact Set.indicator_of_mem hq0' F
      · have hz : F a=0 := by simp [F,ha]
        simp only [Set.indicator_apply,hz,ite_self,tsum_zero]
    _ = _ := rfl

end WP.V5.Local.PhysicalReindex
