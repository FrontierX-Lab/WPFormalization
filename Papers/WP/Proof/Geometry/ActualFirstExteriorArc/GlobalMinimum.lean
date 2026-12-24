import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Normalize

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FirstExteriorArc
open Set Metric WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicDirichlet
open CutNeighborhood
variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) {k : ℕ} (z : Fin k → ℍ)
variable (hinj : ∀ i,InjOn (ambientMap Δ F (z i)) (coreImage Δ F (z i)))
variable (hpair : Pairwise (fun i j => Disjoint
  (ambientMap Δ F (z i) '' coreImage Δ F (z i))
  (ambientMap Δ F (z j) '' coreImage Δ F (z j))))
include hinj hpair

lemma localized_pair_of_short_core_pair (C D : selectedComponents Δ F z)
    (hCD : C≠D) (x y : ℍ) (hx : x∈componentClosure Δ F C.val)
    (hy : y∈componentClosure Δ F D.val) (B : ℝ) (hB : dist x y<B) :
    ∃ p∈localizedPairs Δ F z (dirichletLift Δ UpperHalfPlane.I (cutTrace Δ F)) B,
      dist p.1 p.2<B := by
  have hd := selected_component_closures_pairwise_disjoint Δ F z hinj hpair hCD
  obtain ⟨a,ℓ,hℓ,hℓB,ha,h0,hend,_⟩ := closed_pair_short_frontier_segment _ _
    (componentClosure_closed Δ F C.val) (componentClosure_closed Δ F D.val) hd x y hx hy B hB
  have hlen : dist (a 0) (a ℓ)=ℓ := by
    rw [ha.dist_eq,Real.dist_eq,zero_sub,abs_neg,abs_of_pos hℓ]
  obtain ⟨p,hp,he⟩ := normalize_frontier_pair Δ F z C D hCD (a 0) (a ℓ) h0
    ((componentClosure_closed Δ F D.val).frontier_subset hend) B
    (by rw [hlen];exact hℓB.le)
  exact ⟨p,hp,by rw [he,hlen];exact hℓB⟩

/-- The localized minimum is a minimum over ALL selected actual lift
components and ALL their points. First-exit and common-deck normalization
supply the implication; no global separation result is postulated. -/
lemma localized_minimum_is_global (B : ℝ) (p : ℍ×ℍ)
    (hmin : ∀ q∈localizedPairs Δ F z (dirichletLift Δ UpperHalfPlane.I (cutTrace Δ F)) B,
      dist p.1 p.2≤dist q.1 q.2)
    (hB : dist p.1 p.2<B) :
    ∀ C D : selectedComponents Δ F z,C≠D →
      ∀ x∈componentClosure Δ F C.val,∀ y∈componentClosure Δ F D.val,
        dist p.1 p.2≤dist x y := by
  intro C D hCD x hx y hy
  by_contra hn
  have hlt : dist x y<dist p.1 p.2 := lt_of_not_ge hn
  have hd := selected_component_closures_pairwise_disjoint Δ F z hinj hpair hCD
  obtain ⟨a,ℓ,hℓ,hℓB,ha,h0,hend,_⟩ := closed_pair_short_frontier_segment _ _
    (componentClosure_closed Δ F C.val) (componentClosure_closed Δ F D.val) hd x y hx hy
    (dist p.1 p.2) hlt
  have hlen : dist (a 0) (a ℓ)=ℓ := by
    rw [ha.dist_eq,Real.dist_eq,zero_sub,abs_neg,abs_of_pos hℓ]
  obtain ⟨q,hq,he⟩ := normalize_frontier_pair Δ F z C D hCD (a 0) (a ℓ) h0
    ((componentClosure_closed Δ F D.val).frontier_subset hend) B
    (by rw [hlen];exact (hℓB.trans hB).le)
  have hm := hmin q hq
  rw [he,hlen] at hm
  exact (not_le_of_gt hℓB) hm

/-- A genuine positive shortest separation of the SAME full selected lift
family, attained at actual points, is constructed from any short core pair. -/
theorem exists_global_selected_pair_minimum
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (C₀ D₀ : selectedComponents Δ F z) (hCD : C₀≠D₀)
    (x₀ y₀ : ℍ) (hx : x₀∈componentClosure Δ F C₀.val)
    (hy : y₀∈componentClosure Δ F D₀.val) (B : ℝ) (hB : dist x₀ y₀<B) :
    ∃ C D : selectedComponents Δ F z,C≠D ∧ ∃ x y : ℍ,
      x∈frontier (componentClosure Δ F C.val) ∧ y∈componentClosure Δ F D.val ∧
      0<dist x y ∧ dist x y<B ∧
      ∀ E H : selectedComponents Δ F z,E≠H →
        ∀ u∈componentClosure Δ F E.val,∀ v∈componentClosure Δ F H.val,dist x y≤dist u v := by
  let K := dirichletLift Δ UpperHalfPlane.I (cutTrace Δ F)
  have hK : IsCompact K := isCompact_dirichletLift Δ UpperHalfPlane.I _ (cutTrace_compact Δ F)
  obtain ⟨q,hq,hqB⟩ := localized_pair_of_short_core_pair Δ F z hinj hpair C₀ D₀ hCD x₀ y₀ hx hy B hB
  obtain ⟨p,hp,hpos,hmin⟩ := localizedPairs_minimum Δ F hs hd z hinj hpair K hK B ⟨q,hq⟩
  have hpB : dist p.1 p.2<B := (hmin q hq).trans_lt hqB
  obtain ⟨hxK,_hyT,C,D,hne,hxC,hyD⟩ := hp
  have hxcut : p.1∈upstairsCut Δ F := hxK.2
  refine ⟨C,D,hne,p.1,p.2,componentClosure_cut_point_frontier Δ F C.val p.1 hxC hxcut,
    hyD,hpos,hpB,?_⟩
  exact localized_minimum_is_global Δ F z hinj hpair B p hmin hpB

end WP.V5.Stage1.FirstExteriorArc
