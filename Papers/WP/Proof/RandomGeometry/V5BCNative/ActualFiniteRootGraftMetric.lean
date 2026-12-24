import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteRootGraft
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.Connectivity
import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.AreaSampling

/-! The singleton-root graft preserves the finite code's exact chain metric
and its physical triangle area, with every piece coordinate fixed. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot CyclicReroot RootForestGeometry GraftDeterministic
open WP.V5.Brownian.BC.Geometry

def finiteRootRawEquiv (t : FiniteTree) :
    RawPoint (.inl t) ≃ GraftRawPoint (finiteRootGraft t) :=
  (finiteRootGraftVertexEquiv t).prodCongr (Equiv.refl _)

private theorem finiteRoot_treeGlue (t : FiniteTree) (x y : RawPoint (.inl t)) :
    TreeSideGlue (.inl t) x y ↔
      graftTreeGlue (finiteRootGraft t) (finiteRootRawEquiv t x) (finiteRootRawEquiv t y) := by
  let e := finiteRootGraftVertexEquiv t
  constructor
  · rintro ⟨v,w,j,k,s,hp,rfl,rfl⟩
    refine ⟨e v,e w,j,k,s,(finite_root_graft_paired t v w j k).mp hp,rfl,?_⟩
    rw [finite_root_graft_centre,finite_root_graft_centre]
    rfl
  · rintro ⟨v,w,j,k,s,hp,hx,hy⟩
    let v₀ := e.symm v
    let w₀ := e.symm w
    have hv : e v₀ = v := e.apply_symm_apply _
    have hw : e w₀ = w := e.apply_symm_apply _
    rw [←hv] at hx
    rw [←hv,←hw] at hp hy
    refine ⟨v₀,w₀,j,k,s,(finite_root_graft_paired t v₀ w₀ j k).mpr hp,
      (finiteRootRawEquiv t).injective hx,(finiteRootRawEquiv t).injective ?_⟩
    rw [hy,finite_root_graft_centre,finite_root_graft_centre]
    rfl

private theorem finiteRoot_foldGlue (t : FiniteTree) (x y : RawPoint (.inl t)) :
    FoldSideGlue (.inl t) x y ↔
      graftFoldGlue (finiteRootGraft t) (finiteRootRawEquiv t x) (finiteRootRawEquiv t y) := by
  let e := finiteRootGraftVertexEquiv t
  constructor
  · rintro ⟨v,s,hp,rfl,rfl⟩
    exact ⟨e v,s,(finite_root_graft_leaf t v).mpr hp,rfl,rfl⟩
  · rintro ⟨v,s,hv,hx,hy⟩
    let w := e.symm v
    have he : e w = v := e.apply_symm_apply _
    rw [←he] at hv hx hy
    exact ⟨w,s,(finite_root_graft_leaf t w).mp hv,
      (finiteRootRawEquiv t).injective hx,(finiteRootRawEquiv t).injective hy⟩

private theorem finiteRoot_linkCost (t : FiniteTree) (x y : RawPoint (.inl t)) :
    linkCost (.inl t) x y =
      graftedLinkCost (finiteRootGraft t) (finiteRootRawEquiv t x) (finiteRootRawEquiv t y) := by
  classical
  unfold linkCost graftedLinkCost
  apply if_congr
  · rw [symmetric_gluePair_iff,symmetric_graft_glue_iff]
    exact or_congr (finiteRoot_treeGlue t x y)
      (or_congr (finiteRoot_foldGlue t x y) (finiteRoot_foldGlue t y x))
  · rfl
  · have he : (finiteRootRawEquiv t x).1 = (finiteRootRawEquiv t y).1 ↔ x.1 = y.1 :=
      (finiteRootGraftVertexEquiv t).injective.eq_iff
    split_ifs with h h' h'
    · rfl
    · exact (h' (he.mpr h)).elim
    · exact (h (he.mp h')).elim
    · rfl

theorem finite_root_graft_chainEDistance (t : FiniteTree) (x y : RawPoint (.inl t)) :
    chainEDistance (.inl t) x y =
      graftedChainEDistance (finiteRootGraft t)
        (finiteRootRawEquiv t x) (finiteRootRawEquiv t y) := by
  classical
  unfold chainEDistance graftedChainEDistance
  apply iInf_congr
  intro n
  let e := finiteRootRawEquiv t
  have he : Function.Surjective (fun p : Fin (n + 1) → RawPoint (.inl t) =>
      fun i => e (p i)) := by
    intro p
    exact ⟨fun i => e.symm (p i),funext fun i => e.apply_symm_apply (p i)⟩
  rw [←he.iInf_comp]
  apply iInf_congr
  intro p
  change (if p 0 = x ∧ p ⟨n,by omega⟩ = y then _ else _) =
    (if e (p 0) = e x ∧ e (p ⟨n,by omega⟩) = e y then _ else _)
  simp only [e.injective.eq_iff]
  split_ifs
  · exact Finset.sum_congr rfl (fun i _ => finiteRoot_linkCost t _ _)
  · rfl

private theorem finiteRoot_distance (t : FiniteTree) (x y : RawPoint (.inl t)) :
    chainDistance (.inl t) x y =
      graftedChainDistance (finiteRootGraft t) (finiteRootRawEquiv t x) (finiteRootRawEquiv t y) :=
  congrArg ENNReal.toReal (finite_root_graft_chainEDistance t x y)

theorem finiteRootGraftMetric (t : FiniteTree) : GraftMetricRegularity (finiteRootGraft t) :=
  graftMetricRegularity_of_patch _ (finite_root_graft_cut_rules t)

theorem finiteRootChainMetric (t : FiniteTree) : ChainMetricRegularity (.inl t) where
  finite x y := by rw [finite_root_graft_chainEDistance]; exact (finiteRootGraftMetric t).finite _ _
  self x := by rw [finiteRoot_distance]; exact (finiteRootGraftMetric t).self _
  symm x y := by simp only [finiteRoot_distance]; exact (finiteRootGraftMetric t).symm _ _
  triangle x y z := by
    simp only [finiteRoot_distance]
    exact (finiteRootGraftMetric t).triangle _ _ _

private def finiteRootRawIsometry (t : FiniteTree) :
    letI := chainPremetric (.inl t) (finiteRootChainMetric t)
    letI := graftPremetric (finiteRootGraft t) (finiteRootGraftMetric t)
    RawPoint (.inl t) ≃ᵢ GraftRawPoint (finiteRootGraft t) := by
  letI := chainPremetric (.inl t) (finiteRootChainMetric t)
  letI := graftPremetric (finiteRootGraft t) (finiteRootGraftMetric t)
  exact ⟨finiteRootRawEquiv t, Isometry.of_dist_eq (fun x y => (finiteRoot_distance t x y).symm)⟩

def finiteRootGraftIsometry (t : FiniteTree) :
    GluedSurface (.inl t) (finiteRootChainMetric t) ≃ᵢ
      GraftedSurface (finiteRootGraft t) (finiteRootGraftMetric t) := by
  letI := chainPremetric (.inl t) (finiteRootChainMetric t)
  letI := graftPremetric (finiteRootGraft t) (finiteRootGraftMetric t)
  let e := finiteRootRawIsometry t
  exact {
    toFun := SeparationQuotient.map e
    invFun := SeparationQuotient.map e.symm
    left_inv x := by
      obtain ⟨x,rfl⟩ := SeparationQuotient.surjective_mk x
      rw [SeparationQuotient.map_mk e.isometry.uniformContinuous,
        SeparationQuotient.map_mk e.symm.isometry.uniformContinuous,e.symm_apply_apply]
    right_inv y := by
      obtain ⟨y,rfl⟩ := SeparationQuotient.surjective_mk y
      rw [SeparationQuotient.map_mk e.symm.isometry.uniformContinuous,
        SeparationQuotient.map_mk e.isometry.uniformContinuous,e.apply_symm_apply]
    isometry_toFun := by
      apply Isometry.of_dist_eq
      intro x y
      obtain ⟨x,rfl⟩ := SeparationQuotient.surjective_mk x
      obtain ⟨y,rfl⟩ := SeparationQuotient.surjective_mk y
      rw [SeparationQuotient.map_mk e.isometry.uniformContinuous,
        SeparationQuotient.map_mk e.isometry.uniformContinuous]
      exact e.isometry.dist_eq x y }

theorem finiteRootGraftIsometry_piece (t : FiniteTree) (v : Vertex (.inl t)) (z : Triangle) :
    finiteRootGraftIsometry t (pieceMap (.inl t) (finiteRootChainMetric t) v z) =
      graftPiece (finiteRootGraft t) (finiteRootGraftMetric t)
        (finiteRootGraftVertexEquiv t v) z := by
  let := chainPremetric (.inl t) (finiteRootChainMetric t)
  let := graftPremetric (finiteRootGraft t) (finiteRootGraftMetric t)
  change SeparationQuotient.map (finiteRootRawIsometry t) (SeparationQuotient.mk (v,z)) =
    SeparationQuotient.mk (finiteRootRawIsometry t (v,z))
  exact SeparationQuotient.map_mk (finiteRootRawIsometry t).isometry.uniformContinuous (v,z)

theorem finiteRootGraftIsometry_measurePreserving (t : FiniteTree)
    (h : ∀ v, Continuous (graftPiece (finiteRootGraft t) (finiteRootGraftMetric t) v)) :
    MeasurePreserving (finiteRootGraftIsometry t) (gluedArea (.inl t) (finiteRootChainMetric t))
      (graftedArea (finiteRootGraft t) (finiteRootGraftMetric t)) := by
  let e := finiteRootGraftIsometry t
  let p := pieceMap (.inl t) (finiteRootChainMetric t)
  let q := graftPiece (finiteRootGraft t) (finiteRootGraftMetric t)
  let a := finiteRootGraftVertexEquiv t
  have hcomp (v : Vertex (.inl t)) : e ∘ p v = q (a v) :=
    funext (finiteRootGraftIsometry_piece t v)
  have hcont (v : Vertex (.inl t)) : Continuous (p v) := by
    have he : (e.symm : _ → _) ∘ q (a v) = p v := by
      funext z
      change e.symm (q (a v) z) = p v z
      rw [←congrFun (hcomp v) z]
      exact e.symm_apply_apply _
    exact he ▸ e.symm.isometry.continuous.comp (h _)
  have hm := e.isometry.continuous.measurable
  refine ⟨hm,?_⟩
  change (Measure.sum (fun v => triangleArea.map (p v))).map e =
    Measure.sum (fun v => triangleArea.map (q v))
  rw [Measure.map_sum hm.aemeasurable]
  calc
    _ = Measure.sum (fun v => triangleArea.map (q (a v))) := by
      congr 1
      funext v
      rw [Measure.map_map hm (hcont v).measurable,hcomp v]
    _ = _ := Measure.sum_comp_equiv a (fun v => triangleArea.map (q v))

end WP.V5.Brownian.BC.FiniteForestGeometry
