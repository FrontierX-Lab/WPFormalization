import Papers.WP.Proof.Geometry.ActualStrongTraceCollars.Collars

/-! Compress the actual compact waist-and-arc neighborhood through its
recorded collars. The compression fixes the spine and preserves the whole
compact surface and all its labeled boundary circles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Filter Topology

namespace WP.V5.Stage1.LeafNeighborhood
open WP.V5.Stage1.StrongTrace
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry

private def inwardRadius (L : ℝ) (t : Ici (0 : ℝ)) : Ici (0 : ℝ) :=
  ⟨max (L + t.val / (L + 1)) t.val, by
    change 0 ≤ max (L+t.val/(L+1)) t.val
    exact (show 0 ≤ t.val from t.property).trans (le_max_right _ _)⟩

private theorem continuous_inwardRadius (L : ℝ) : Continuous (inwardRadius L) :=
  ((continuous_const.add (continuous_subtype_val.div_const (L+1))).max continuous_subtype_val).subtype_mk _

private theorem inwardRadius_injective {L : ℝ} (hL : 0 < L) : Function.Injective (inwardRadius L) := by
  apply StrictMono.injective
  intro s t h
  change max (L+s.val/(L+1)) s.val < max (L+t.val/(L+1)) t.val
  have h' : s.val < t.val := h
  have hPos : 0 < L+1 := by linarith
  have hAffine : L+s.val/(L+1) < L+t.val/(L+1) := by
    simpa only [add_comm L] using add_lt_add_left (div_lt_div_of_pos_right h' hPos) L
  exact max_lt_max hAffine h'

private theorem inwardRadius_lower {L : ℝ} (hL : 0 < L) (t : Ici (0 : ℝ)) :
    L ≤ (inwardRadius L t).val := by
  change L ≤ max (L+t.val/(L+1)) t.val
  have h : 0 ≤ t.val/(L+1) := div_nonneg t.property (by linarith)
  exact (le_add_of_nonneg_right h).trans (le_max_left _ _)

private theorem inwardRadius_eq_self {L : ℝ} (hL : 0 < L) (t : Ici (0 : ℝ))
    (ht : L+1 ≤ t.val) : inwardRadius L t = t := by
  apply Subtype.ext
  change max (L+t.val/(L+1)) t.val = t.val
  apply max_eq_right
  have h := mul_le_mul_of_nonneg_left ht hL.le
  have h' : t.val / (L+1) ≤ t.val-L := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  linarith

private theorem inwardRadius_onto {L : ℝ} (hL : 0 < L) (t : Ici (0 : ℝ))
    (ht : L ≤ t.val) : ∃ s, inwardRadius L s = t := by
  by_cases hs : L+1 ≤ t.val
  · exact ⟨t,inwardRadius_eq_self hL t hs⟩
  · let s : Ici (0 : ℝ) := ⟨(t.val-L)*(L+1),mul_nonneg (sub_nonneg.mpr ht) (by linarith)⟩
    refine ⟨s,Subtype.ext ?_⟩
    have hAff : L+s.val/(L+1) = t.val := by
      change L + ((t.val-L)*(L+1))/(L+1) = t.val
      rw [mul_div_cancel_right₀ (t.val-L) (by linarith : L+1 ≠ 0)]
      ring
    have hle : s.val ≤ t.val := by
      have h := mul_nonneg hL.le (sub_nonneg.mpr (le_of_not_ge hs))
      change (t.val-L)*(L+1) ≤ t.val
      nlinarith
    change max (L+s.val/(L+1)) s.val = t.val
    rw [hAff,max_eq_left hle]

universe u w
variable {X : Type u} [MetricSpace X]

/-- The whole recorded compact neighborhood, with its genuine boundary
collars, fits homeomorphically into any open region containing the same
spine. Its image is the spine together with one complete closed tail of
every recorded collar. -/
theorem moving_edge_neighborhood_compress_into_spine_region
    (N : EmbeddedNetwork.{u,w} X) (D : NeighborhoodData N)
    (hC : SpineCollars D)
    (V : Set X) (hV : IsOpen V) (hN : N.support ⊆ V) :
    ∃ (E : (BoundaryWalkSpace N D.rotation × Ici (0:ℝ)) ≃ₜ
        {p : D.region | p.val ∉ N.support}) (L : ℝ) (hL : 0 < L)
      (S : Set X) (J : D.region ≃ₜ S),
      IsCompact S ∧ S ⊆ V ∧
      S = N.support ∪ {x | ∃ (q : BoundaryWalkSpace N D.rotation) (t : Ici (0:ℝ)),
        L ≤ t.val ∧ (E (q,t)).val.val = x} ∧
      N.support ⊆ interior S ∧
      frontier S = range (fun q : BoundaryWalkSpace N D.rotation =>
        (E (q,⟨L,hL.le⟩)).val.val) ∧
      (∀ p : D.region, p.val ∈ N.support → (J p).val = p.val) ∧
      (∀ q, (J (D.boundaryHomeo q).val).val = (E (q,⟨L,hL.le⟩)).val.val) ∧
      ∀ p : D.region, p.val ∈ frontier D.region ↔ (J p).val ∈ frontier S := by
  classical
  obtain ⟨E,hE⟩ := hC
  let W := BoundaryWalkSpace N D.rotation
  let _ : CompactSpace D.region := isCompact_iff_compactSpace.mp D.compact
  have hF : IsClosed {x : D.region | x.val ∈ frontier D.region} :=
    isClosed_frontier.preimage continuous_subtype_val
  let _ : CompactSpace {x : D.region // x.val ∈ frontier D.region} :=
    isCompact_iff_compactSpace.mp hF.isCompact
  let _ : CompactSpace W := D.boundaryHomeo.symm.compactSpace
  let K := D.region ∩ Vᶜ
  have hK : IsCompact K := D.compact.inter_right hV.isClosed_compl
  let radial : K → ℝ := fun x =>
    (E.symm ⟨⟨x.val,x.property.1⟩,fun hx => x.property.2 (hN hx)⟩).2.val
  have hRadial : Continuous radial := by
    exact continuous_subtype_val.comp (continuous_snd.comp (E.symm.continuous.comp
      ((continuous_subtype_val.subtype_mk _).subtype_mk _)))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨b,hb⟩ := (isCompact_range hRadial).bddAbove
  let L : ℝ := max b 0+1
  have hL : 0 < L := by have := le_max_right b 0; dsimp [L]; linarith
  have hTail (q : W) (t : Ici (0:ℝ)) (ht : L ≤ t.val) : (E (q,t)).val.val ∈ V := by
    by_contra h
    let x : K := ⟨(E (q,t)).val.val,(E (q,t)).val.property,h⟩
    have hx : radial x = t.val := by
      change (E.symm (E (q,t))).2.val = t.val
      rw [E.symm_apply_apply]
    have hle := hb (mem_range_self (f := radial) x)
    rw [hx] at hle
    have h' := le_max_left b 0
    change max b 0 + 1 ≤ t.val at ht
    exact (not_lt_of_ge (hle.trans h')) ((lt_add_one _).trans_le ht)
  let F (x : D.region) : D.region :=
    if hx : x.val ∈ N.support then x else
      let p := E.symm ⟨x,hx⟩
      (E (p.1,inwardRadius L p.2)).val
  have hFixed (x : D.region) (hx : x.val ∈ N.support) : F x = x := dite_eq_left hx
  have hNot (x : D.region) (hx : x.val ∉ N.support) :
      F x = (E ((E.symm ⟨x,hx⟩).1,inwardRadius L (E.symm ⟨x,hx⟩).2)).val := dite_eq_right hx
  have hCollar (p : W × Ici (0:ℝ)) : F (E p).val = (E (p.1,inwardRadius L p.2)).val := by
    rw [hNot (E p).val (E p).property,E.symm_apply_apply]
  have hFinj : Function.Injective F := by
    intro x y hxy
    by_cases hx : x.val ∈ N.support <;> by_cases hy : y.val ∈ N.support
    · rwa [hFixed x hx,hFixed y hy] at hxy
    · rw [hFixed x hx,hNot y hy] at hxy
      exact ((E _).property (hxy ▸ hx)).elim
    · rw [hNot x hx,hFixed y hy] at hxy
      exact ((E _).property (hxy.symm ▸ hy)).elim
    · rw [hNot x hx,hNot y hy] at hxy
      have hp := E.injective (Subtype.ext hxy)
      have hFirst := congrArg Prod.fst hp
      have hSecond := inwardRadius_injective hL (congrArg Prod.snd hp)
      have hPair : E.symm ⟨x,hx⟩ = E.symm ⟨y,hy⟩ := Prod.ext hFirst hSecond
      exact congrArg Subtype.val (E.symm.injective hPair)
  let Slab (T : ℝ) := Set.range (fun p : W × Icc (0:ℝ) T => (E (p.1,⟨p.2.val,p.2.property.1⟩)).val)
  have hSlabCompact (T : ℝ) : IsCompact (Slab T) := isCompact_range (by
    apply continuous_subtype_val.comp
    apply E.continuous.comp
    exact continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  have hSlab : IsClosed (Slab (L+1)) := (hSlabCompact (L+1)).isClosed
  have hId (x : D.region) (hx : x ∉ Slab (L+1)) : F x = x := by
    by_cases hSupport : x.val ∈ N.support
    · exact hFixed x hSupport
    · let p := E.symm ⟨x,hSupport⟩
      have hp : E p = ⟨x,hSupport⟩ := E.apply_symm_apply _
      have hR : L+1 ≤ p.2.val := by
        by_contra! h
        exact hx ⟨(p.1,⟨p.2.val,p.2.property,h.le⟩),congrArg Subtype.val hp⟩
      have h := hCollar p
      rw [inwardRadius_eq_self hL _ hR,Prod.eta,hp] at h
      exact h
  have hCont : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x.val ∈ N.support
    · have hxSlab : x ∈ (Slab (L+1))ᶜ := by
        rintro ⟨p,hp⟩
        have hp' : (E (p.1,⟨p.2.val,p.2.property.1⟩)).val.val = x.val :=
          congrArg (fun z : D.region => z.val) hp
        exact (E (p.1,⟨p.2.val,p.2.property.1⟩)).property (hp'.symm ▸ hx)
      have hEq : ∀ᶠ y in 𝓝 x, id y = F y := Filter.mem_of_superset
        (hSlab.isOpen_compl.mem_nhds hxSlab) (fun y hy => (hId y hy).symm)
      exact continuousAt_id.congr hEq
    · let U : Set D.region := {x | x.val ∉ N.support}
      have hU : IsOpen U := N.support_compact.isClosed.isOpen_compl.preimage continuous_subtype_val
      have hUCont : ContinuousOn F U := by
        apply continuousOn_iff_continuous_domRestrict.mpr
        have h : U.domRestrict F = fun y =>
            (E ((E.symm y).1,inwardRadius L (E.symm y).2)).val := by
          funext y
          exact hNot y.val y.property
        rw [h]
        exact continuous_subtype_val.comp (E.continuous.comp
          ((continuous_fst.prodMk ((continuous_inwardRadius L).comp continuous_snd)).comp E.symm.continuous))
      exact (hUCont x hx).continuousAt (hU.mem_nhds hx)
  let S := Set.range (fun x : D.region => (F x).val)
  let f : D.region → S := fun x => ⟨(F x).val,mem_range_self x⟩
  have hBij : Function.Bijective f := by
    refine ⟨fun x y he => hFinj (Subtype.ext (congrArg (fun z : S => z.val) he)),?_⟩
    rintro ⟨y,x,hy⟩
    exact ⟨x,Subtype.ext hy⟩
  let J := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hBij)
    ((continuous_subtype_val.comp hCont).subtype_mk _)
  have hCompact : IsCompact S := isCompact_range (continuous_subtype_val.comp hCont)
  have hShape : S = N.support ∪ {x | ∃ (q : W) (t : Ici (0:ℝ)),
      L ≤ t.val ∧ (E (q,t)).val.val = x} := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      change (F p).val ∈ N.support ∪ _
      by_cases hp : p.val ∈ N.support
      · exact Or.inl (by rw [hFixed p hp]; exact hp)
      · rw [hNot p hp]
        exact Or.inr ⟨(E.symm ⟨p,hp⟩).1,_,inwardRadius_lower hL _,rfl⟩
    · rintro (hx | ⟨q,t,ht,rfl⟩)
      · let p : D.region := ⟨x,interior_subset (D.support_interior hx)⟩
        exact ⟨p,congrArg Subtype.val (hFixed p hx)⟩
      · obtain ⟨s,hs⟩ := inwardRadius_onto hL t ht
        refine ⟨(E (q,s)).val,?_⟩
        change (F (E (q,s)).val).val = (E (q,t)).val.val
        rw [hCollar]
        simpa only [Prod.fst,Prod.snd] using congrArg (fun a => (E (q,a)).val.val) hs
  let A := Subtype.val '' Slab L
  have hAClosed : IsClosed A := ((hSlabCompact L).image continuous_subtype_val).isClosed
  have hAbove (q : W) (t : Ici (0:ℝ)) (ht : 0 < t.val) : (E (q,t)).val.val ∈ interior D.region := by
    by_contra hn
    have hF' : (E (q,t)).val.val ∈ frontier D.region :=
      ⟨subset_closure (E (q,t)).val.property,hn⟩
    obtain ⟨w,hw⟩ := D.boundaryHomeo.surjective ⟨(E (q,t)).val,hF'⟩
    have he : E (w,⟨0,by simp⟩) = E (q,t) :=
      Subtype.ext ((hE w).trans (congrArg Subtype.val hw))
    exact ht.ne' (congrArg (fun p : W × Ici (0:ℝ) => p.2.val) (E.injective he)).symm
  let U := interior D.region \ A
  have hU : IsOpen U := isOpen_interior.sdiff hAClosed
  have hUS : U ⊆ S := by
    intro y hy
    rw [hShape]
    by_cases h : y ∈ N.support
    · exact Or.inl h
    · let z : D.region := ⟨y,interior_subset hy.1⟩
      let p := E.symm ⟨z,h⟩
      have hp : E p = ⟨z,h⟩ := E.apply_symm_apply _
      have hLarge : L < p.2.val := by
        by_contra! hSmall
        apply hy.2
        refine ⟨z,⟨(p.1,⟨p.2.val,p.2.property,hSmall⟩),?_⟩,rfl⟩
        exact congrArg Subtype.val hp
      exact Or.inr ⟨p.1,p.2,hLarge.le,congrArg (fun e => e.val.val) hp⟩
  have hSpine : N.support ⊆ interior S := by
    intro y hy
    apply interior_mono hUS
    rw [hU.interior_eq]
    refine ⟨D.support_interior hy,?_⟩
    rintro ⟨z,⟨p,hp⟩,hz⟩
    exact (E (p.1,⟨p.2.val,p.2.property.1⟩)).property
      ((congrArg (fun x : D.region => x.val) hp |>.trans hz).symm ▸ hy)
  have hLarger (q : W) (t : Ici (0:ℝ)) (ht : L < t.val) : (E (q,t)).val.val ∈ interior S := by
    apply interior_mono hUS
    rw [hU.interior_eq]
    refine ⟨hAbove q t (hL.trans ht),?_⟩
    rintro ⟨z,⟨p,hp⟩,hz⟩
    have he : E (p.1,⟨p.2.val,p.2.property.1⟩) = E (q,t) :=
      Subtype.ext (Subtype.ext ((congrArg (fun x : D.region => x.val) hp).trans hz))
    have ht' : p.2.val = t.val := congrArg (fun u : W × Ici (0:ℝ) => u.2.val) (E.injective he)
    exact ht.not_ge (ht' ▸ p.2.property.2)
  have hFront : frontier S = range (fun q : W => (E (q,⟨L,hL.le⟩)).val.val) := by
    ext y
    constructor
    · intro hy
      have hS : y ∈ S := hCompact.isClosed.closure_eq ▸ hy.1
      rw [hShape] at hS
      rcases hS with h | ⟨q,t,ht,rfl⟩
      · exact (hy.2 (hSpine h)).elim
      · have ht' : t.val = L := le_antisymm
          (le_of_not_gt (fun h => hy.2 (hLarger q t h))) ht
        exact ⟨q,congrArg (fun t => (E (q,t)).val.val) (Subtype.ext ht'.symm)⟩
    · rintro ⟨q,rfl⟩
      refine ⟨subset_closure ?_,?_⟩
      · rw [hShape]
        exact Or.inr ⟨q,⟨L,hL.le⟩,le_rfl,rfl⟩
      · intro hInside
        let t₀ (x : ℝ) : Ici (0:ℝ) := ⟨max x 0,show 0 ≤ max x 0 from le_max_right x 0⟩
        let f (x : ℝ) := (E (q,t₀ x)).val.val
        have hct : Continuous t₀ := (continuous_id.max continuous_const).subtype_mk _
        have hf : Continuous f := continuous_subtype_val.comp (continuous_subtype_val.comp
          (E.continuous.comp (continuous_const.prodMk hct)))
        let O := f ⁻¹' interior S
        have hO : IsOpen O := isOpen_interior.preimage hf
        have hIn : L ∈ O := by
          change f L ∈ interior S
          have hEq : t₀ L = ⟨L,hL.le⟩ := Subtype.ext (max_eq_left hL.le)
          change (E (q,t₀ L)).val.val ∈ interior S
          rw [hEq]
          exact hInside
        obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hO L hIn
        let x := L-ε/2
        have hx : x ∈ Metric.ball L ε := by
          change dist (L-ε/2) L < ε
          rw [Real.dist_eq,show L-ε/2-L = -(ε/2) by ring,abs_neg,abs_of_nonneg (by positivity)]
          linarith
        have hMem : f x ∈ S := interior_subset (hBall hx)
        rw [hShape] at hMem
        rcases hMem with h | ⟨p,t,ht,hEq⟩
        · exact (E (q,t₀ x)).property h
        · have he : E (p,t) = E (q,t₀ x) :=
            Subtype.ext (Subtype.ext hEq)
          have htEq : t.val = max x 0 := congrArg (fun p : W × Ici (0:ℝ) => p.2.val) (E.injective he)
          have hxL : x < L := by change L-ε/2 < L; linarith
          exact ((max_lt_iff.mpr ⟨hxL,hL⟩).not_ge (htEq ▸ ht))
  have hMap (q : W) : (J (D.boundaryHomeo q).val).val = (E (q,⟨L,hL.le⟩)).val.val := by
    change (F (D.boundaryHomeo q).val).val = _
    rw [← hE q,hCollar]
    have h : inwardRadius L (⟨0,by simp⟩ : Ici (0:ℝ)) = ⟨L,hL.le⟩ := by
      apply Subtype.ext
      change max (L+0/(L+1)) 0 = L
      simp [hL.le]
    exact congrArg (fun a => (E (q,a)).val.val) h
  refine ⟨E,L,hL,S,J,hCompact,?_,hShape,hSpine,hFront,?_,hMap,?_⟩
  · rintro _ ⟨x,rfl⟩
    change (F x).val ∈ V
    by_cases hx : x.val ∈ N.support
    · rw [hFixed x hx]
      exact hN hx
    · rw [hNot x hx]
      exact hTail _ _ (inwardRadius_lower hL _)
  · intro p hp
    change (F p).val = p.val
    rw [hFixed p hp]
  · intro p
    constructor
    · intro hp
      obtain ⟨q,hq⟩ := D.boundaryHomeo.surjective ⟨p,hp⟩
      rw [hFront]
      have he : (D.boundaryHomeo q).val = p := congrArg Subtype.val hq
      exact ⟨q,(hMap q).symm.trans (congrArg (fun z : D.region => (J z).val) he)⟩
    · rw [hFront]
      rintro ⟨q,hq⟩
      have he : (D.boundaryHomeo q).val = p := J.injective (Subtype.ext ((hMap q).trans hq))
      exact he ▸ (D.boundaryHomeo q).property

end WP.V5.Stage1.LeafNeighborhood
