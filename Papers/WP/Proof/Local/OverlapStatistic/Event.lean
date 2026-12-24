import Papers.WP.Proof.Local.ActualOverlapCover.Data
import Papers.WP.Proof.Local.CarrierPartition.Unique

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.OverlapStatistic
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.BasedCarrier WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Local.TupleAnnular WP.V5.Local.FixedTuple WP.V5.Local.SupportEvent WP.V5.Local.CarrierPartition
open WP.V5.Stage1.OverlapCover
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (SP : SupportingPieceClassics B hc)

/-- The literal original tuple overlap event is EXACTLY existence of two
original physical support carriers with intersecting interiors. No native
fullness/code/variance conclusion is a field of this equivalence. -/
theorem physical_overlap_pair_iff_carriers {j : ℕ}
    (a b : PrimitiveDeckTuple (sourceGroup B.surface h) j) :
    physicalOverlapPair B hc h SP (a,b) ↔
      ∃Y Z : CarrierImage B hc SP,
        physicalWordSupport B hc h SP Y.val (fun i=>(a.val i : PSL2)) ∧
        physicalWordSupport B hc h SP Z.val (fun i=>(b.val i : PSL2)) ∧
        ¬Disjoint Y.val Z.val:=by
  constructor
  · rintro ⟨D,E,s,t,hov⟩
    let Y:=filledInterior B hc h (shortBasedWords (fun i=>(a.val i : PSL2))) D SP s
    let Z:=filledInterior B hc h (shortBasedWords (fun i=>(b.val i : PSL2))) E SP t
    have hY : physicalWordSupport B hc h SP Y (fun i=>(a.val i : PSL2)):=by
      refine ⟨D,?_⟩
      rw [filledImages_word_catalog]
      exact ⟨s,rfl⟩
    have hZ : physicalWordSupport B hc h SP Z (fun i=>(b.val i : PSL2)):=by
      refine ⟨E,?_⟩
      rw [filledImages_word_catalog]
      exact ⟨t,rfl⟩
    refine ⟨⟨Y,physicalWordSupport_mem_allFilledImages B hc h SP Y _ hY⟩,
      ⟨Z,physicalWordSupport_mem_allFilledImages B hc h SP Z _ hZ⟩,hY,hZ,?_⟩
    exact Set.not_disjoint_iff_nonempty_inter.mpr hov
  · rintro ⟨Y,Z,⟨D,hY⟩,⟨E,hZ⟩,hov⟩
    rw [filledImages_word_catalog] at hY hZ
    obtain ⟨s,hs⟩:=hY
    obtain ⟨t,ht⟩:=hZ
    refine ⟨D,E,s,t,?_⟩
    rw [←hs,←ht]
    exact Set.not_disjoint_iff_nonempty_inter.mp hov

/-- Exact uniqueness uses the true canonical physical-support theorem,
including the cyclic NONSIMPLE primitive branch and all arities. -/
theorem physical_support_carrier_unique {j : ℕ}
    (a : PrimitiveDeckTuple (sourceGroup B.surface h) j)
    (Y Z : CarrierImage B hc SP)
    (hY : physicalWordSupport B hc h SP Y.val (fun i=>(a.val i : PSL2)))
    (hZ : physicalWordSupport B hc h SP Z.val (fun i=>(a.val i : PSL2))) : Y=Z:=by
  apply Subtype.ext
  exact physicalWordSupport_unique B hc h SP _ a.property.2 _ _ hY hZ

/-- Each primitive tuple pair contributes at most one ordered physical
carrier pair. The source overlap sum therefore loses no hidden support
multiplicity, including coincident carriers. -/
theorem physical_overlap_carrier_indicator_sum {j : ℕ}
    (a b : PrimitiveDeckTuple (sourceGroup B.surface h) j) (C : ℝ≥0∞) :
    (∑'Y : CarrierImage B hc SP,∑'Z : CarrierImage B hc SP,
      if physicalWordSupport B hc h SP Y.val (fun i=>(a.val i : PSL2)) ∧
        physicalWordSupport B hc h SP Z.val (fun i=>(b.val i : PSL2)) ∧ ¬Disjoint Y.val Z.val then C else 0)=
      if physicalOverlapPair B hc h SP (a,b) then C else 0:=by
  by_cases hp : physicalOverlapPair B hc h SP (a,b)
  · obtain ⟨Y0,Z0,hY0,hZ0,hov⟩:=(physical_overlap_pair_iff_carriers B hc h SP a b).mp hp
    have hzY (Y : CarrierImage B hc SP) (hne : Y≠Y0) :
        ¬physicalWordSupport B hc h SP Y.val (fun i=>(a.val i : PSL2)):=
      fun hY=>hne (physical_support_carrier_unique B hc h SP a Y Y0 hY hY0)
    have hzZ (Z : CarrierImage B hc SP) (hne : Z≠Z0) :
        ¬physicalWordSupport B hc h SP Z.val (fun i=>(b.val i : PSL2)):=
      fun hZ=>hne (physical_support_carrier_unique B hc h SP b Z Z0 hZ hZ0)
    rw [tsum_eq_single Y0 (fun Y hne=>by simp only [hzY Y hne,false_and,ite_false,tsum_zero])]
    rw [tsum_eq_single Z0 (fun Z hne=>by simp only [hzZ Z hne,false_and,and_false,ite_false])]
    simp only [hY0,hZ0,hov,hp,true_and,not_false_eq_true,ite_true]
  · have hz (Y Z : CarrierImage B hc SP) :
        ¬(physicalWordSupport B hc h SP Y.val (fun i=>(a.val i : PSL2)) ∧
          physicalWordSupport B hc h SP Z.val (fun i=>(b.val i : PSL2)) ∧ ¬Disjoint Y.val Z.val):=by
      intro he
      exact hp ((physical_overlap_pair_iff_carriers B hc h SP a b).mpr ⟨Y,Z,he⟩)
    simp only [hz,ite_false,tsum_zero,hp]

end WP.V5.Stage1.OverlapStatistic
