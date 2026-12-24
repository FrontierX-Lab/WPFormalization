import Papers.WP.Proof.Local.DisjointSourceWindow.Shortness

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal BigOperators
namespace WP.V5.Stage1.DisjointSourceWindow
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local.SupportConjugation
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CarrierCut
open WP.V5.CutSupport WP.V5.WindowRecords WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
   (R S : ℝ) (j k : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (q : (Fin k→PSL2)→ℝ≥0∞)


variable (P Q : SupportingPieceClassics B hc)


open WP.V5.Stage1.PhysicalPairCut



/-- Every ORIGINAL nonzero disjoint physical pair is represented by the
actual common cut in uniform R,S,j,k-only windows and caps. Those bounds
are derived from the two genuine frame windows, not assumed as fields. -/
theorem nonzero_original_disjoint_pair_represented (hR : 0≤R) (hS : 0≤S)
    (hf : Measurable f) (hq : Measurable q)
    (YZ : CarrierImage B hc P×CarrierImage B hc Q) (hDisj : Disjoint YZ.1.val YZ.2.val)
    (hn : physicalProduct B hc h P Q R S j k f q YZ≠0) :
    RepresentedPhysicalPair (W:=pairCurveWindow R S j k) B hc l beta (pairRootCap R S j k) P Q YZ:=by
  let F:=boundaryCatalogue B (normalizedPiece B hc l P YZ.1)∪
    boundaryCatalogue B (normalizedPiece B hc l Q YZ.2)
  have hShort : F⊆B.curves.short (pairCurveWindow R S j k):=
    nonzero_pair_union_catalogue_short B hc h l beta R S j k f q P Q hR hS hf hq YZ hn
  have hSimple : ∀gamma∈F,WP.External.ShortFillingGeometry.SimpleTrace B gamma:=
    DisjointCarriers.disjoint_carrier_union_catalogue_simple B hc l P Q YZ.1 YZ.2
  have hDisjoint : ∀gamma∈F,∀delta∈F,gamma≠delta→Disjoint (B.curves.trace gamma) (B.curves.trace delta):=
    fun a ha b hb hab=>DisjointCarriers.disjoint_carrier_union_catalogue_disjoint
      B hc l P Q YZ.1 YZ.2 hDisj a b ha hb hab
  let kappa:=nativeEdges B hc l F
  let hi:=nativeEdges_injective B hc l F
  let hs:=nativeEdges_simple B hc l F hSimple
  let hd:=nativeEdges_disjoint B hc l F hDisjoint
  let D:=cutData B hc l kappa hi hs hd beta
  obtain ⟨c,d,hcd,hY,hZ,hCover⟩:=DisjointCarriers.disjoint_carriers_actual_children_cover_all_edges
    B hc l beta P Q YZ.1 YZ.2 hDisj
  have heY:=CommonCutFibres.actual_child_fibre_eq_original_physical B hc h l beta kappa hi hs hd
    P YZ.1 c hY R j f hf
  have heZ:=CommonCutFibres.actual_child_fibre_eq_original_physical B hc h l beta kappa hi hs hd
    Q YZ.2 d hZ S k q hq
  have hnY : actualFibre R j f (actualComponentCoreGroup B hc h l kappa hi hs hd beta c)≠0:=by
    intro hz
    exact hn (by rw [physicalProduct,←heY,hz,zero_mul])
  have hnZ : actualFibre S k q (actualComponentCoreGroup B hc h l kappa hi hs hd beta d)≠0:=by
    intro hz
    exact hn (by rw [physicalProduct,←heZ,hz,mul_zero])
  have hcBound:=WP.V5.NativeRootBudget.nonzero_component_type_bound B hc h l kappa hi hs hd beta c R hR j f hf hnY
  have hdBound:=WP.V5.NativeRootBudget.nonzero_component_type_bound B hc h l kappa hi hs hd beta d S hS k q hq hnZ
  let roots : Fin 2→Fin D.components:=![c,d]
  have he : PairCutCover.Eligible D (pairRootCap R S j k) roots:=by
    refine ⟨?_,?_,?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [roots]
    · intro i
      fin_cases i
      · exact hcBound.trans (Nat.add_le_add_right (le_max_left _ _) 2)
      · exact hdBound.trans (Nat.add_le_add_right (le_max_right _ _) 2)
    · intro e
      obtain ⟨b,hh|hh⟩:=hCover e
      · exact ⟨b,0,hh⟩
      · exact ⟨b,1,hh⟩
  exact ⟨⟨F,hShort,hSimple,hDisjoint⟩,⟨⟨roots,he⟩,hY,hZ⟩⟩

/-- The represented NN value is EXACTLY the original disjoint physical
pair value after applying the actual source windows. The zero case needs
neither a representing carrier nor a selection convention. -/
theorem represented_product_eq_original_disjoint (hR : 0≤R) (hS : 0≤S)
    (hf : Measurable f) (hq : Measurable q)
    (YZ : CarrierImage B hc P×CarrierImage B hc Q) :
    representedPhysicalProduct (W:=pairCurveWindow R S j k) B hc h l beta
      (pairRootCap R S j k) R S j k f q P Q YZ=
    if Disjoint YZ.1.val YZ.2.val then physicalProduct B hc h P Q R S j k f q YZ else 0:=by
  by_cases hDisj : Disjoint YZ.1.val YZ.2.val
  · rw [ite_eq_left hDisj]
    by_cases hn : physicalProduct B hc h P Q R S j k f q YZ=0
    · simp only [representedPhysicalProduct,hn,ite_self]
    · exact ite_eq_left (nonzero_original_disjoint_pair_represented
        B hc h l beta R S j k f q P Q hR hS hf hq YZ hDisj hn)
  · rw [ite_eq_right hDisj]
    apply ite_eq_right
    rintro ⟨F,hF⟩
    exact hDisj (physicalPairInCut_disjoint B hc l beta
      (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
      (nativeEdges_simple B hc l F.val F.property.2.1)
      (nativeEdges_disjoint B hc l F.val F.property.2.2)
      (pairRootCap R S j k) P Q YZ hF)

end WP.V5.Stage1.DisjointSourceWindow
