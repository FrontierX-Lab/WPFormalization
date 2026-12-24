import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.RibbonCollapse

/-! Compactness upgrades germwise strip separation to one positive radial
width. In particular global injectivity is not an extra geometric premise
when the local charts already identify the actual neighbouring strips. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped unitInterval
universe u v

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration

variable {X : Type u} [MetricSpace X] (N : EmbeddedNetwork.{u, v} X) (R : NetworkRotation N)

/-- On the compact literal boundary-walk domain one may choose a common
width from the local strip geometry, preserving the given ambient open set. -/
theorem exists_uniform_ribbon_width
    (f : C(BoundaryWalkSpace N R × I, X))
    (hZero : ∀ p, f (p,0) = boundaryWalk N R p)
    (U : Set X) (hU : IsOpen U) (hSU : N.support ⊆ U)
    (hLocal : ∀ x ∈ N.support, ∃ (V : Set X) (ε : ℝ), IsOpen V ∧ x ∈ V ∧ 0 < ε ∧
      (∀ p : BoundaryWalkSpace N R × I, 0 < p.2.val → p.2.val < ε → f p ∈ V →
        f p ∉ N.support) ∧
      ∀ p q : BoundaryWalkSpace N R × I, 0 < p.2.val → p.2.val < ε →
        0 < q.2.val → q.2.val < ε → f p ∈ V → f q ∈ V → f p = f q → p = q) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ p : BoundaryWalkSpace N R × I, p.2.val < ε → f p ∈ U) ∧
      (∀ p : BoundaryWalkSpace N R × I, 0 < p.2.val → p.2.val < ε → f p ∉ N.support) ∧
      InjOn f {p | 0 < p.2.val ∧ p.2.val < ε} := by
  let : CompactSpace (BoundaryWalkSpace N R) := compact_boundaryWalkSpace N R
  let W := BoundaryWalkSpace N R
  let Y := W × I
  let K : Set Y := univ ×ˢ {0}
  have hK : IsCompact K := isCompact_univ.prod isCompact_singleton
  have hK₀ (p : Y) (hp : p ∈ K) : p.2 = 0 := hp.2
  have hKS (p : Y) (hp : p ∈ K) : f p ∈ N.support := by
    have he : p = (p.1,0) := Prod.ext rfl (hK₀ p hp)
    rw [he,hZero]
    exact boundaryWalk_mem_support N R p.1
  let good : Set (Y × Y) := {p | 0 < p.1.2.val → 0 < p.2.2.val → f p.1 = f p.2 → p.1 = p.2}
  let free : Set Y := {p | 0 < p.2.val → f p ∉ N.support}
  have hNear (V : Set X) (ε : ℝ) (hV : IsOpen V) :
      IsOpen ({p : Y | p.2.val < ε} ∩ f ⁻¹' V) :=
    (isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd)).inter
      (hV.preimage f.continuous)
  have hGood : K ×ˢ K ⊆ interior good := by
    rintro ⟨p,q⟩ hpq
    by_cases he : f p = f q
    · obtain ⟨V,ε,hV,hpV,hε,_,hI⟩ := hLocal (f p) (hKS p hpq.1)
      let O : Set Y := {w : Y | w.2.val < ε} ∩ f ⁻¹' V
      have hO : IsOpen O := hNear V ε hV
      have hOG : O ×ˢ O ⊆ good := by
        rintro ⟨w,z⟩ ⟨hw,hz⟩ hw₀ hz₀ hwz
        exact hI w z hw₀ hw.1 hz₀ hz.1 hw.2 hz.2 hwz
      apply interior_maximal hOG (hO.prod hO)
      have hpε : p.2.val < ε := by rw [hK₀ p hpq.1]; exact hε
      have hqε : q.2.val < ε := by rw [hK₀ q hpq.2]; exact hε
      have hqV : f q ∈ V := he ▸ hpV
      exact ⟨⟨hpε,hpV⟩,⟨hqε,hqV⟩⟩
    · let O : Set (Y × Y) := {w | f w.1 ≠ f w.2}
      have hO : IsOpen O :=
        (isClosed_eq (f.continuous.comp continuous_fst) (f.continuous.comp continuous_snd)).isOpen_compl
      exact interior_maximal (show O ⊆ good from fun _ hn _ _ h => False.elim (hn h)) hO he
  have hFree : K ⊆ interior free := by
    intro p hp
    obtain ⟨V,ε,hV,hpV,hε,hLocalFree,_⟩ := hLocal (f p) (hKS p hp)
    let O : Set Y := {q : Y | q.2.val < ε} ∩ f ⁻¹' V
    have hO : O ⊆ free := fun q h hq₀ => hLocalFree q hq₀ h.1 h.2
    apply interior_maximal hO (hNear V ε hV)
    exact ⟨by change p.2.val < ε; rw [hK₀ p hp]; exact hε,hpV⟩
  obtain ⟨A,B,hA,hB,hKA,hKB,hAB⟩ := generalized_tube_lemma hK hK isOpen_interior hGood
  let S := ((A ∩ B) ∩ interior free) ∩ f ⁻¹' U
  have hS : IsOpen S := ((hA.inter hB).inter isOpen_interior).inter (hU.preimage f.continuous)
  have hKS' : K ⊆ S := fun p hp => ⟨⟨⟨hKA hp,hKB hp⟩,hFree hp⟩,hSU (hKS p hp)⟩
  obtain ⟨A',B',_,hB',hAA',h0B',hAB'⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hS hKS'
  have hB₀ : (0 : I) ∈ B' := h0B' (mem_singleton 0)
  obtain ⟨ε,hε,hεB⟩ := Metric.mem_nhds_iff.mp (hB'.mem_nhds hB₀)
  have hSmall (p : Y) (hp : p.2.val < ε) : p ∈ S := by
    apply hAB'
    refine ⟨hAA' (mem_univ _),hεB ?_⟩
    change dist (p.2 : ℝ) (0 : ℝ) < ε
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg p.2.property.1] using hp
  refine ⟨ε,hε,fun p hp => (hSmall p hp).2,?_ ,?_⟩
  · intro p hp₀ hp
    have hFree' : p ∈ free := interior_subset (hSmall p hp).1.2
    exact hFree' hp₀
  · intro p hp q hq he
    have hGood' : (p,q) ∈ good := interior_subset
      (hAB ⟨(hSmall p hp.2).1.1.1,(hSmall q hq.2).1.1.2⟩)
    exact hGood' hp.1 hq.1 he

end WP.V5.Stage1.GeodesicNeighborhood
