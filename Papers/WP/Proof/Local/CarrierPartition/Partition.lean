import Papers.WP.Proof.Local.CarrierPartition.Unique

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical ENNReal
namespace WP.V5.Local.CarrierPartition
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.SupportEvent WP.V5.Local.SupportConjugation WP.V5.Local.WordClusters
open WP.V5.Local.FixedTuple
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- Literal existence of an original actual nonannular physical word
support. No supporting image, decoder, distribution or desired identity is
supplied as a field. Elementary terms and factorial-zero mass are separate. -/
def nonannularPrimitiveTupleSubset (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc) (j : ℕ) :
    Set (PrimitiveDeckTuple (sourceGroup B.surface h) j) :=
  {a | ∃ Y : Set B.surface.Point, physicalWordSupport B hc h SP Y (fun i => (a.val i : PSL2))}

theorem nonannularPrimitiveTupleSubset_invariant (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc) (j : ℕ) :
    ConjugationInvariant (sourceGroup B.surface h) j (nonannularPrimitiveTupleSubset B hc h SP j) := by
  intro g a
  constructor
  · rintro ⟨Y,hY⟩
    exact ⟨Y,(physicalWordSupport_conjugate_iff B hc h SP Y (fun i => (a.val i : PSL2)) g).mp hY⟩
  · rintro ⟨Y,hY⟩
    exact ⟨Y,(physicalWordSupport_conjugate_iff B hc h SP Y (fun i => (a.val i : PSL2)) g).mpr hY⟩

/-- Exact OUTER sum over actual physical carrier IMAGES for the original
nonannular tuple event. Actual primitive root choice-independence and proved
single-valued physical support ensure that each tuple is counted once.
All radii/arities and full frame tests are retained. -/
theorem nonannular_tuple_carrier_partition (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (R : ℝ) (j : ℕ) (x : PSL2) (f : (Fin j → PSL2) → ℝ≥0∞) :
    tupleSum (sourceGroup B.surface h) R j (nonannularPrimitiveTupleSubset B hc h SP j) f x=
      ∑' Y : CarrierImage B hc SP, tupleSum (sourceGroup B.surface h) R j
        (ambientPhysicalTupleSubset B hc h SP Y.val j) f x := by
  symm
  unfold tupleSum
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ nonannularPrimitiveTupleSubset B hc h SP j
  · obtain ⟨Y,hY⟩ := ha
    let Y0 : CarrierImage B hc SP := ⟨Y,physicalWordSupport_mem_allFilledImages B hc h SP Y _ hY⟩
    have hz (Z : CarrierImage B hc SP) (hZ : Z≠Y0) :
        (if a ∈ ambientPhysicalTupleSubset B hc h SP Z.val j then
          (windowFrames (sourceGroup B.surface h) R j a).indicator
            (fun y => f (readTuple (sourceGroup B.surface h) j y a)) x else 0)=0 := by
      have hn : a ∉ ambientPhysicalTupleSubset B hc h SP Z.val j := by
        intro hm
        apply hZ
        apply Subtype.ext
        exact physicalWordSupport_unique B hc h SP (fun i => (a.val i : PSL2)) a.property.2 Z.val Y hm hY
      simp [hn]
    rw [tsum_eq_single Y0 hz]
    have hY0 : a ∈ ambientPhysicalTupleSubset B hc h SP Y0.val j := hY
    have ha' : a ∈ nonannularPrimitiveTupleSubset B hc h SP j := ⟨Y,hY⟩
    simp only [hY0,ha',ite_true]
  · have hn (Y : CarrierImage B hc SP) : a ∉ ambientPhysicalTupleSubset B hc h SP Y.val j := by
      intro hm
      exact ha ⟨Y.val,hm⟩
    simp only [hn,ite_false,tsum_zero,ha]

end WP.V5.Local.CarrierPartition
