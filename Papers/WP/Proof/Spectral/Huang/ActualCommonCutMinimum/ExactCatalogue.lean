import Papers.WP.Proof.Spectral.Huang.ActualCommonCutMinimum.Source
import Papers.WP.Proof.Local.PhysicalPairCut.Catalogue

/-! The two-way identification of actual active Huang carriers and their common cut. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v u0 v0 w0

open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal

namespace WP.V5.AHCommonMinimum
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.SupportConjugation
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.Stage1.CarrierSourceExistence
open WP.V5.Stage1.PhysicalPairCut
open WP.V5.NSSecond WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport
open WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable {n : ℕ} (β : Fin n ≃ ParabolicCuspClass l.group)

private theorem target_association_of_images {T : ℝ}
    (SP : SupportingPieceClassics B hc)
    (t : PairCatalogueTarget B hc l β T)
    (p : CarrierImage B hc SP × CarrierImage B hc SP)
    (hp : targetImages B hc l β t = (p.1.val,p.2.val)) :
    CatalogueAssociation B hc l β (JointTopology.eulerCap (4*T)) SP SP t.1 p :=
  ⟨t.2,(congrArg Prod.fst hp).symm,(congrArg Prod.snd hp).symm⟩

private theorem target_unique_of_images {T : ℝ}
    (SP : SupportingPieceClassics B hc)
    (t s : PairCatalogueTarget B hc l β T)
    (p : CarrierImage B hc SP × CarrierImage B hc SP)
    (ht : targetImages B hc l β t = (p.1.val,p.2.val))
    (hs : targetImages B hc l β s = (p.1.val,p.2.val)) : t = s := by
  have ht' := target_association_of_images B hc l β SP t p ht
  have hs' := target_association_of_images B hc l β SP s p hs
  have he := catalogue_association_unique B hc l β (JointTopology.eulerCap (4*T))
    SP SP t.1 s.1 p ht' hs'
  rcases t with ⟨F,a⟩
  rcases s with ⟨D,b⟩
  change F = D at he
  subst D
  congr 1
  exact ordered_roots_unique B hc l β _ _ _ _ (JointTopology.eulerCap (4*T)) SP SP p a b
    ⟨(congrArg Prod.fst ht).symm,(congrArg Prod.snd ht).symm⟩
    ⟨(congrArg Prod.fst hs).symm,(congrArg Prod.snd hs).symm⟩

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u0,v0} Ψ}
  {H : HyperbolicCurveGeometry.{u0,v0,w0} G} {A : AmbientRealization H}
  {hcA : CompleteAmbient A} {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB)
  (h : DeckRegularity B.surface)

include W0 h in
private theorem target_child_has_short_primitive {T : ℝ}
    (t : PairCatalogueTarget B hc l β T) (i : Fin 2)
    (f : ℝ → ℝ) (hf : targetOrbitalValue B hc l β t i f T ≠ 0) :
    ∃ γ ∈ nonsimpleCatalogue B T, MinimalCarrierImage B γ.val
      ((targetPiece B hc l β t i).point '' intrinsicInterior (targetPiece B hc l β t i).model) := by
  have he := pieceAt_orbital_eq_ambient_minimum B hc l β
    (nativeEdges B hc l t.1.val) (nativeEdges_injective B hc l t.1.val)
    (nativeEdges_simple B hc l t.1.val t.1.property.2.1)
    (nativeEdges_disjoint B hc l t.1.val t.1.property.2.2) W0 h (t.2.val i) f T
  change targetOrbitalValue B hc l β t i f T = _ at he
  rw [he] at hf
  obtain ⟨γ,hγ,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  obtain ⟨hT,hNS,hMin⟩ := Finset.mem_filter.mp hγ
  exact ⟨⟨γ,hNS⟩,Finset.mem_subtype.mpr hT,hMin⟩

include W0 h in
/-- The physical common-cut assignment is onto every nonzero ordered
original target. Both component weights are preserved for all later
Huang tests on the same cut. -/
private theorem exists_active_carrier_pair_embedding_onto_target {T : ℝ}
    (SP : SupportingPieceClassics B hc)
    (c : {γ : B.curves.Primitive // ¬ SimpleTrace B γ} → CarrierImage B hc SP)
    (hReal : ∀ γ, ∃ (Q : IntrinsicPiece B) (_ : IntrinsicRegionData B Q)
      (_ : IntrinsicBoundaryData B Q),
      Q.point '' intrinsicInterior Q.model = (c γ).val ∧
      MinimalCarrierImage B γ.val (Q.point '' intrinsicInterior Q.model))
    (f q : ℝ → ℝ) :
    ∃ e : ActiveCarrierPair B hc l β SP f q T ↪ PairCatalogueTarget B hc l β T,
      (∀ p, targetImages B hc l β (e p) = (p.val.1.val,p.val.2.val)) ∧
      (∀ p (w : ℝ → ℝ) (S : ℝ),
        targetOrbitalValue B hc l β (e p) 0 w S =
          recordWeight B hc l β (carrierRecord B hc l β SP p.val.1) w S ∧
        targetOrbitalValue B hc l β (e p) 1 w S =
          recordWeight B hc l β (carrierRecord B hc l β SP p.val.2) w S) ∧
      ∀ t, targetOrbitalValue B hc l β t 0 f T ≠ 0 →
        targetOrbitalValue B hc l β t 1 q T ≠ 0 → ∃ p, e p = t := by
  obtain ⟨e,hImage,hWeight⟩ := exists_active_carrier_pair_embedding B hc l β W0 h SP f q T
  refine ⟨e,hImage,hWeight,?_⟩
  intro t hf hq
  obtain ⟨γ,_,hγ⟩ := target_child_has_short_primitive B hc l β W0 h t 0 f hf
  obtain ⟨δ,_,hδ⟩ := target_child_has_short_primitive B hc l β W0 h t 1 q hq
  obtain ⟨Y,RY,BY,hY,hYr⟩ := hReal γ
  obtain ⟨Z,RZ,BZ,hZ,hZr⟩ := hReal δ
  let κ := nativeEdges B hc l t.1.val
  let hκ := nativeEdges_injective B hc l t.1.val
  let hS := nativeEdges_simple B hc l t.1.val t.1.property.2.1
  let hD := nativeEdges_disjoint B hc l t.1.val t.1.property.2.2
  have hY' := (minimal_carrier_image_unique B γ.val Y (targetPiece B hc l β t 0) RY BY
    (pieceAt_region B hc l κ hκ hS hD β (t.2.val 0))
    (pieceAt_boundaryData B hc l κ hκ hS hD β (t.2.val 0)) hYr hγ).symm.trans hY
  have hZ' := (minimal_carrier_image_unique B δ.val Z (targetPiece B hc l β t 1) RZ BZ
    (pieceAt_region B hc l κ hκ hS hD β (t.2.val 1))
    (pieceAt_boundaryData B hc l κ hκ hS hD β (t.2.val 1)) hZr hδ).symm.trans hZ
  have hEq : targetImages B hc l β t = ((c γ).val,(c δ).val) :=
    Prod.ext hY' hZ'
  have hAssoc := target_association_of_images B hc l β SP t (c γ,c δ) hEq
  have hd := physicalPairInCut_disjoint B hc l β _ _ _ _
    (JointTopology.eulerCap (4*T)) SP SP (c γ,c δ) hAssoc
  have hf' : targetOrbitalValue B hc l β t 0 f T =
      recordWeight B hc l β (carrierRecord B hc l β SP (c γ)) f T :=
    actual_child_orbital_eq_preassigned_record B hc l β W0 h _ _ _ _ (t.2.val 0) SP (c γ)
      hY'.symm f T
  have hq' : targetOrbitalValue B hc l β t 1 q T =
      recordWeight B hc l β (carrierRecord B hc l β SP (c δ)) q T :=
    actual_child_orbital_eq_preassigned_record B hc l β W0 h _ _ _ _ (t.2.val 1) SP (c δ)
      hZ'.symm q T
  let p : ActiveCarrierPair B hc l β SP f q T := ⟨(c γ,c δ),hd,hf' ▸ hf,hq' ▸ hq⟩
  exact ⟨p,target_unique_of_images B hc l β SP (e p) t (c γ,c δ) (hImage p) hEq⟩

include W0 h in
/-- The entire original disjoint Huang pair sum equals the full common-cut catalogue,
with both independent weights and original ordered multiplicities. -/
theorem original_disjoint_nonsimple_pairs_eq_actual_catalogue
    (f q:ℝ→ℝ) (T:ℝ) (hf:∀x,0≤f x) (hq:∀x,0≤q x):
    ENNReal.ofReal (∑gamma∈nonsimpleCatalogue B T,∑delta∈nonsimpleCatalogue B T,
      if Disjoint (B.curves.trace gamma.val) (B.curves.trace delta.val) then
        primitiveWeight B f T gamma.val*primitiveWeight B q T delta.val else 0) =
    ∑'t:PairCatalogueTarget B hc l β T,
      ENNReal.ofReal (targetOrbitalValue B hc l β t 0 f T)*
        ENNReal.ofReal (targetOrbitalValue B hc l β t 1 q T):=by
  obtain ⟨SP,c,r,hReal,hRecord,hGeom,hWeight⟩:=
    exists_actual_weighted_record_pair_partition W0 B hc h l β
  let pool:Finset (CarrierImage B hc SP):=(nonsimpleCatalogue B T).image c
  let cr:=carrierRecord B hc l β SP
  have hr(gamma:{gamma:B.curves.Primitive//¬SimpleTrace B gamma}):r gamma=cr (c gamma):=by
    exact ((hRecord gamma).2 _ (carrier_record_image B hc l β SP (c gamma))).symm
  have hPool:(nonsimpleCatalogue B T).image r=pool.image cr:=by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro gamma _hgamma
    exact hr gamma
  have hPush(V:StarRecord B hc l β→ℝ):
      (∑s∈(nonsimpleCatalogue B T).image r,V s)=∑Y∈pool,V (cr Y):=by
    rw [hPool,Finset.sum_image]
    intro Y _hY Z _hZ he
    exact carrierRecord_injective B hc l β SP he
  have hDisj:=hWeight T f q (fun U V=>if Disjoint U V then 1 else 0)
  simp_rw [hGeom] at hDisj
  simp only [ite_mul,one_mul,zero_mul] at hDisj
  rw [hPush] at hDisj
  simp_rw [hPush] at hDisj
  have hImage(Y:CarrierImage B hc SP):recordImage B hc l β (cr Y)=Y.val:=
    carrier_record_image B hc l β SP Y
  simp_rw [hImage] at hDisj
  let weight(Y Z:CarrierImage B hc SP):ℝ≥0∞:=
    if Disjoint Y.val Z.val then
      ENNReal.ofReal (recordWeight B hc l β (cr Y) f T)*
        ENNReal.ofReal (recordWeight B hc l β (cr Z) q T) else 0
  have hTerm(Y Z:CarrierImage B hc SP):
      0≤(if Disjoint Y.val Z.val then
        recordWeight B hc l β (cr Y) f T*recordWeight B hc l β (cr Z) q T else 0):=by
    split_ifs
    · exact mul_nonneg (recordWeight_nonnegative B hc l β _ f T hf)
        (recordWeight_nonnegative B hc l β _ q T hq)
    · exact le_refl 0
  have hNN:ENNReal.ofReal (∑Y∈pool,∑Z∈pool,
      if Disjoint Y.val Z.val then
        recordWeight B hc l β (cr Y) f T*recordWeight B hc l β (cr Z) q T else 0)=
      ∑Y∈pool,∑Z∈pool,weight Y Z:=by
    rw [ENNReal.ofReal_sum_of_nonneg (fun Y _=>Finset.sum_nonneg (fun Z _=>hTerm Y Z))]
    apply Finset.sum_congr rfl
    intro Y _hY
    rw [ENNReal.ofReal_sum_of_nonneg (fun Z _=>hTerm Y Z)]
    apply Finset.sum_congr rfl
    intro Z _hZ
    by_cases hd:Disjoint Y.val Z.val
    · simp only [weight,hd,ite_true]
      exact ENNReal.ofReal_mul (recordWeight_nonnegative B hc l β _ f T hf)
    · simp only [weight,hd,ite_false,ENNReal.ofReal_zero]
  have hSupport (Y : CarrierImage B hc SP) (φ : ℝ → ℝ)
      (hY : Y ∉ pool) : recordWeight B hc l β (cr Y) φ T = 0 := by
    rw [recordWeight_eq_fibre W0 B hc h l β SP c r hReal hRecord (cr Y) φ T]
    apply Finset.sum_eq_zero
    intro γ hγ
    obtain ⟨hγ,he⟩ := Finset.mem_filter.mp hγ
    rw [hr γ] at he
    have hEq := carrierRecord_injective B hc l β SP he
    exact (hY (hEq ▸ Finset.mem_image_of_mem c hγ)).elim
  have hyZ (Y : CarrierImage B hc SP) :
      (∑' Z : CarrierImage B hc SP, weight Y Z) = ∑ Z ∈ pool, weight Y Z :=
    tsum_eq_sum (s := pool) (fun Z hZ => by simp only [weight,hSupport Z q hZ,ENNReal.ofReal_zero,mul_zero,ite_self])
  have hPoolComplete :
      (∑' Y : CarrierImage B hc SP, ∑' Z : CarrierImage B hc SP, weight Y Z) =
      ∑ Y ∈ pool, ∑ Z ∈ pool, weight Y Z := by
    simp_rw [hyZ]
    apply tsum_eq_sum (s := pool)
    intro Y hY
    simp only [weight,hSupport Y f hY,ENNReal.ofReal_zero,zero_mul,ite_self,Finset.sum_const_zero]
  obtain ⟨e,hImages,hValues,hOnto⟩ :=
    exists_active_carrier_pair_embedding_onto_target B hc l β W0 h SP c hReal f q
  let W (t : PairCatalogueTarget B hc l β T) :=
    ENNReal.ofReal (targetOrbitalValue B hc l β t 0 f T) *
      ENNReal.ofReal (targetOrbitalValue B hc l β t 1 q T)
  have hOnto' (t : PairCatalogueTarget B hc l β T) (ht : t ∉ Set.range e) : W t = 0 := by
    unfold W
    by_cases h0 : targetOrbitalValue B hc l β t 0 f T = 0
    · simp only [h0,ENNReal.ofReal_zero,zero_mul]
    · by_cases h1 : targetOrbitalValue B hc l β t 1 q T = 0
      · simp only [h1,ENNReal.ofReal_zero,mul_zero]
      · exact (ht (hOnto t h0 h1)).elim
  have hFull : (∑' p : ActiveCarrierPair B hc l β SP f q T,W (e p)) = ∑' t,W t := by
    let E : ActiveCarrierPair B hc l β SP f q T ≃ Set.range e :=
      Equiv.ofInjective e e.injective
    calc
      _ = (∑' t : Set.range e,W t.val) := E.tsum_eq (fun t => W t.val)
      _ = _ := by
        rw [tsum_subtype (Set.range e) W]
        apply tsum_congr
        intro t
        by_cases ht : t ∈ Set.range e
        · exact Set.indicator_of_mem ht _
        · rw [Set.indicator_of_notMem ht,hOnto' t ht]
  calc
    _=ENNReal.ofReal (∑Y∈pool,∑Z∈pool,
      if Disjoint Y.val Z.val then
        recordWeight B hc l β (cr Y) f T*recordWeight B hc l β (cr Z) q T else 0):=
      congrArg ENNReal.ofReal hDisj
    _=∑Y∈pool,∑Z∈pool,weight Y Z:=hNN
    _ = (∑' Y : CarrierImage B hc SP, ∑' Z : CarrierImage B hc SP, weight Y Z) :=
      hPoolComplete.symm
    _ = (∑' p : ActiveCarrierPair B hc l β SP f q T,W (e p)) := by
      rw [show (∑' Y : CarrierImage B hc SP, ∑' Z : CarrierImage B hc SP, weight Y Z) =
        ∑' p : ActiveCarrierPair B hc l β SP f q T,
          ENNReal.ofReal (recordWeight B hc l β (cr p.val.1) f T) *
            ENNReal.ofReal (recordWeight B hc l β (cr p.val.2) q T) from
        disjoint_carrier_sum_eq_active B hc l β SP f q T]
      apply tsum_congr
      intro p
      dsimp only [W]
      rw [(hValues p f T).1,(hValues p q T).2]
    _ = _ := hFull

end WP.V5.AHCommonMinimum
