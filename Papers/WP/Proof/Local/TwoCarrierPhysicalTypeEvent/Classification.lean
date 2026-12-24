import Papers.WP.Proof.Local.TwoCarrierPhysicalTypeEvent.Source

/-! Exhaustive and unique original geometric types for disjoint physical
carriers, before selecting the two frame tests or using WP disintegration. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal

namespace WP.V5.Stage1.PairTypeEvent
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutSupport WP.V5.CarrierRootedCut WP.V5.CarrierCut WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.PhysicalPairCut WP.V5.Stage1.PairTypedSupport WP.V5.Stage1.PairFixedTypes
open WP.V5.Stage1.GlobalPairWindows WP.V5.Local.CutSlot

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n ≃ ParabolicCuspClass l.group)
  (P Q : SupportingPieceClassics B hc) (YZ : CarrierImage B hc P × CarrierImage B hc Q)

private theorem bare_witness_cut_is_union {r : ℕ}
    (kap : Fin r → Classes.Primitive l.group) (hi : Function.Injective kap)
    (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kap i)).axis)
      (Ico 0 (Classes.length l.group (kap i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (kap i)) (Classes.trace l.group (kap j)))
    (roots : Fin 2 → Fin (cutData B hc l kap hi hs hd beta).components)
    (hRoots : Function.Injective roots)
    (hCover : ∀ e : Fin r, ∃ b : Fin 2, ∃ i : Fin 2,
      (cutData B hc l kap hi hs hd beta).edgeVertex (e,b) = roots i)
    (hImages : YZ.1.val = childImage B hc l beta kap hi hs hd (roots 0) ∧
      YZ.2.val = childImage B hc l beta kap hi hs hd (roots 1)) :
    MarkedCut.orderedCut l.group kap =
      (boundaryCatalogue B (normalizedPiece B hc l P YZ.1) ∪
        boundaryCatalogue B (normalizedPiece B hc l Q YZ.2)).image
        (primitiveEquiv B.surface hc B.curves l) := by
  let D := cutData B hc l kap hi hs hd beta
  let size := fun i => 2*D.genus (roots i)+D.boundaryCount (roots i)
  let M := max (size 0) (size 1)
  have hSize (i : Fin 2) : size i ≤ M+2 := by
    have hmax : size i ≤ M := by
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    omega
  have hp : PhysicalPairInCut B hc l beta kap hi hs hd M P Q YZ :=
    ⟨⟨roots,hRoots,hSize,hCover⟩,hImages⟩
  have hUnion := physical_pair_in_cut_catalogue_eq B hc l beta kap hi hs hd M P Q YZ hp
  rw [hUnion,Finset.image_image,MarkedCut.orderedCut]
  apply Finset.image_congr
  intro i _
  exact (Equiv.apply_symm_apply (primitiveEquiv B.surface hc B.curves l) (kap i)).symm

private theorem bare_witness_types_unique
    {k1 k2 m1 m2 : ℕ} {g a h b : Fin 2 → ℕ}
    (hp : BarePhysicalPairType B hc l beta k1 k2 g a P Q YZ)
    (hq : BarePhysicalPairType B hc l beta m1 m2 h b P Q YZ) :
    k1 = m1 ∧ k2 = m2 ∧ g = h ∧ a = b := by
  obtain ⟨r,kap,ki,ks,kd,roots,hRoots,hCover,hMatches,hk1,hk2,hImages⟩ := hp
  obtain ⟨s,tau,ti,ts,td,others,hOthers,hCover',hMatches',hm1,hm2,hImages'⟩ := hq
  have he := (bare_witness_cut_is_union B hc l beta P Q YZ kap ki ks kd roots hRoots hCover hImages).trans
    (bare_witness_cut_is_union B hc l beta P Q YZ tau ti ts td others hOthers hCover' hImages').symm
  let e := rootEquiv B hc l beta kap ki ks kd tau ti ts td he
  have himage (i : Fin 2) : childImage B hc l beta kap ki ks kd (roots i) =
      childImage B hc l beta tau ti ts td (e (roots i)) :=
    congrArg (fun C : IntrinsicPiece B => C.point '' intrinsicInterior C.model)
      (pieceAt_rootEquiv B hc l beta kap ki ks kd tau ti ts td he (roots i))
  have hroot (i : Fin 2) : e (roots i) = others i := by
    apply childImage_injective B hc l beta tau ti ts td
    rw [← himage i]
    fin_cases i
    · exact hImages.1.symm.trans hImages'.1
    · exact hImages.2.symm.trans hImages'.2
  refine ⟨?_,?_,funext (fun i => ?_),funext (fun i => ?_)⟩
  · rw [← hk1,← hm1,slot_degree_same_cut B hc l beta kap ki ks kd tau ti ts td he, hroot 0]
  · rw [← hk2,← hm2,slot_degree_same_cut B hc l beta kap ki ks kd tau ti ts td he, hroot 1]
  · rw [← (hMatches i).1,← (hMatches' i).1,← hroot i]
    exact (genus_rootEquiv B hc l beta kap ki ks kd tau ti ts td he (roots i)).symm
  · rw [← (hMatches i).2,← (hMatches' i).2,← hroot i]
    exact cusp_count_same_cut B hc l beta kap ki ks kd tau ti ts td he (roots i)

/-- The type event in the actual fixed-type disintegration is exactly the
original geometric classification: every ordered pair of disjoint interiors
has one and only one ordered pair of its genus/cusp/slot types. It is
intrinsic even for pairs contributing zero to the chosen frame integrals. -/
theorem physical_disjoint_iff_unique_ordered_types :
    Disjoint YZ.1.val YZ.2.val ↔
      ∃! ty : ℕ × ℕ × (Fin 2 → ℕ) × (Fin 2 → ℕ),
        BarePhysicalPairType B hc l beta ty.1 ty.2.1 ty.2.2.1 ty.2.2.2 P Q YZ := by
  constructor
  · intro hDisj
    let F := boundaryCatalogue B (normalizedPiece B hc l P YZ.1) ∪
      boundaryCatalogue B (normalizedPiece B hc l Q YZ.2)
    have hSimple := DisjointCarriers.disjoint_carrier_union_catalogue_simple B hc l P Q YZ.1 YZ.2
    have hDisjoint := DisjointCarriers.disjoint_carrier_union_catalogue_disjoint B hc l P Q YZ.1 YZ.2 hDisj
    let kap := nativeEdges B hc l F
    let hi := nativeEdges_injective B hc l F
    let hs := nativeEdges_simple B hc l F hSimple
    let hd := nativeEdges_disjoint B hc l F (fun a ha b hb hab => hDisjoint a b ha hb hab)
    let D := cutData B hc l kap hi hs hd beta
    obtain ⟨c,d,hcd,hY,hZ,hCover⟩ := DisjointCarriers.disjoint_carriers_actual_children_cover_all_edges
      B hc l beta P Q YZ.1 YZ.2 hDisj
    let roots : Fin 2 → Fin D.components := ![c,d]
    let ty : ℕ × ℕ × (Fin 2 → ℕ) × (Fin 2 → ℕ) :=
      ⟨Fintype.card (CarrierSide D c),Fintype.card (CarrierSide D d),
        fun i => D.genus (roots i),fun i => cuspCount D (roots i)⟩
    have hTy : BarePhysicalPairType B hc l beta ty.1 ty.2.1 ty.2.2.1 ty.2.2.2 P Q YZ := by
      refine ⟨F.card,kap,hi,hs,hd,roots,?_,?_,fun _ => ⟨rfl,rfl⟩,rfl,rfl,hY,hZ⟩
      · intro i j he
        fin_cases i <;> fin_cases j <;> simp_all [roots]
      · intro i
        obtain ⟨b,hb|hb⟩ := hCover i
        · exact ⟨b,0,hb⟩
        · exact ⟨b,1,hb⟩
    refine ⟨ty,hTy,?_⟩
    intro s hs
    obtain ⟨ha,hb,hc,hd⟩ := bare_witness_types_unique B hc l beta P Q YZ hs hTy
    exact Prod.ext ha (Prod.ext hb (Prod.ext hc hd))
  · rintro ⟨ty,ht,_⟩
    exact bare_types_disjoint B hc l beta ty.1 ty.2.1 ty.2.2.1 ty.2.2.2 P Q YZ ht

/-- Summing all actual ordered types recovers the physical disjoint-pair
contribution exactly once, for every nonnegative weight on the two images. -/
theorem physical_ordered_type_partition
    (weight : CarrierImage B hc P × CarrierImage B hc Q → ℝ≥0∞) :
    (∑' ty : ℕ × ℕ × (Fin 2 → ℕ) × (Fin 2 → ℕ),
      ∑' YZ : CarrierImage B hc P × CarrierImage B hc Q,
        if BarePhysicalPairType B hc l beta ty.1 ty.2.1 ty.2.2.1 ty.2.2.2 P Q YZ
        then weight YZ else 0) =
    ∑' YZ : CarrierImage B hc P × CarrierImage B hc Q,
      if Disjoint YZ.1.val YZ.2.val then weight YZ else 0 := by
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro YZ
  by_cases hDisj : Disjoint YZ.1.val YZ.2.val
  · obtain ⟨ty,ht,hu⟩ := (physical_disjoint_iff_unique_ordered_types B hc l beta P Q YZ).mp hDisj
    rw [ite_eq_left hDisj,tsum_eq_single ty,ite_eq_left ht]
    intro t hne
    exact ite_eq_right (fun hd => hne (hu t hd))
  · rw [ite_eq_right hDisj]
    have hn (t : ℕ × ℕ × (Fin 2 → ℕ) × (Fin 2 → ℕ)) :
        ¬BarePhysicalPairType B hc l beta t.1 t.2.1 t.2.2.1 t.2.2.2 P Q YZ :=
      fun ht => hDisj (bare_types_disjoint B hc l beta t.1 t.2.1 t.2.2.1 t.2.2.2 P Q YZ ht)
    simp only [ite_eq_right (hn _),tsum_zero]

end WP.V5.Stage1.PairTypeEvent
