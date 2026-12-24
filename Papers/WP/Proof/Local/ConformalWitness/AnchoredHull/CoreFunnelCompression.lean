import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.AmbientFunnelPushIn
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FunnelCollarSupports
import Papers.WP.Proof.Geometry.ActualFiniteCuspPushIn

/-! Move the complete original core cover into its own open convex
core by pushing its genuine finitely many funnels inward. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicCusps.PushIn

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C₀ : Set ℍ)

local notation "Q" => OrbitSurface Γ
local notation "D" => imageDomain Γ C₀
local notation "F" x:max => connectedComponentIn Dᶜ (OrbitSurface.projection Γ x)
local notation "J" => range (fun p : ↥(Dᶜ : Set Q) => connectedComponentIn Dᶜ (Subtype.val p))

set_option maxHeartbeats 2900000 in
-- The construction joins the finitely many actual closed funnel supports.
/-- The actual ambient core compression preserves the entire closed core
throughout its homotopy. -/
theorem exists_actual_core_funnel_compression_preserving_core
    (hInv : Invariant Γ C₀) (hClosed : IsClosed C₀)
    (hConv : GeodesicallyConvex C₀) (hGeo : LocallyGeodesicBoundary C₀)
    (hCompact : IsCompact (boundary Γ C₀)) (o : ℍ) (ho : o ∈ interior C₀) :
    ∃ e : Q ≃ₜ interior D,
      ∃ H : ContinuousMap.Homotopy (ContinuousMap.id Q)
        ⟨fun x => (e x).val,continuous_subtype_val.comp e.continuous⟩,
        ∀ t x, x ∈ D → H (t,x) ∈ D := by
  classical
  let hFinite := finite_actual_core_funnel_components Γ C₀ hInv hClosed hConv hGeo hCompact o ho
  let : Fintype J := hFinite.fintype
  choose p hp using fun k : J => k.property
  choose x hx using fun k : J => OrbitSurface.projection_surjective Γ (p k).val
  have hxOut (k : J) : x k ∉ C₀ := fun h =>
    (p k).property (hx k ▸ mem_image_of_mem (OrbitSurface.projection Γ) h)
  have hSrc (k : J) : F (x k) = k.val := by
    rw [hx k]
    exact hp k
  choose g hg sign hs d hd hChart hOuter hSign hAxis hPrim hBound using
    fun k : J => actual_core_funnel_full_collar_geometry Γ C₀ hInv hClosed hConv hGeo
      hCompact o ho (x k) (hxOut k)
  let Z (k : J) := Subgroup.zpowers (g k : SL(2, ℝ))
  let j (k : J) := cyclicInclusion Γ (g k)
  let r (k : J) (q : OrbitSurface (Z k)) := sign k * actualCyclicRadius (Z k) (g k) (hg k) rfl q
  let a (k : J) : ℝ := d k / 2
  have hda (k : J) : d k < a k := by dsimp [a]; linarith [hd k]
  have ha (k : J) : a k < 0 := div_neg_of_neg_of_pos (hd k) (by norm_num)
  let U (k : J) : Set Q := j k '' {q | a k < r k q}
  let T (k : J) : Set Q := j k '' {q | 0 ≤ r k q}
  have hU (k : J) : IsOpen (U k) := (cyclicInclusion_isOpenMap Γ (g k)) _
    (isOpen_lt continuous_const (continuous_const.mul (actualCyclicRadius_continuous (Z k) (g k) (hg k) rfl)))
  have hT (k : J) : T k ⊆ U k := image_mono (fun _ h => (ha k).trans_le h)
  have hClosure (k : J) : closure (U k) = j k '' {q | a k ≤ r k q} :=
    actual_core_cyclic_tail_support_closure Γ C₀ hInv hClosed hConv hGeo hCompact o ho
      (x k) (hxOut k) (g k) (hg k) (sign k) (hs k) (hOuter k) (hAxis k) (a k) (ha k).le
  have hTD (k : J) : T k = closure k.val := by
    have h := actual_core_cyclic_tail_support_closure Γ C₀ hInv hClosed hConv hGeo hCompact o ho
      (x k) (hxOut k) (g k) (hg k) (sign k) (hs k) (hOuter k) (hAxis k) 0 le_rfl
    change closure (j k '' {q | 0 < r k q}) = T k at h
    rw [hOuter k,hSrc k] at h
    exact h.symm
  have hDisj : Pairwise (fun k m : J => Disjoint (closure (U k)) (closure (U m))) := by
    intro k m hkm
    rw [hClosure k,hClosure m]
    have hF : F (x k) ≠ F (x m) := fun h => hkm (Subtype.ext ((hSrc k).symm.trans (h.trans (hSrc m))))
    have hk (q : OrbitSurface (Z k)) (hq : d k < r k q) (hneg : r k q ≤ 0) : j k q ∈ D := by
      rcases hneg.eq_or_lt with he|hl
      · exact (imageDomain_closed Γ C₀ hInv hClosed).frontier_subset
          (((hSign k q hq).2).mpr he)
      · exact interior_subset (((hSign k q hq).1).mpr hl)
    have hm (q : OrbitSurface (Z m)) (hq : d m < r m q) (hneg : r m q ≤ 0) : j m q ∈ D := by
      rcases hneg.eq_or_lt with he|hl
      · exact (imageDomain_closed Γ C₀ hInv hClosed).frontier_subset
          (((hSign m q hq).2).mpr he)
      · exact interior_subset (((hSign m q hq).1).mpr hl)
    exact (actual_core_funnel_extended_collars_disjoint Γ C₀ hInv hClosed hConv hGeo o ho
      (x k) (x m) (hxOut k) (hxOut m) hF (g k) (g m) (hg k) (hg m) (sign k) (sign m)
      (d k) (d m) (hPrim k) (hPrim m) (hAxis k) (hAxis m) (hOuter k) (hOuter m)
      hk hm (hBound k) (hBound m)).mono
        (image_mono (fun _ h => (hda k).trans_le h))
        (image_mono (fun _ h => (hda m).trans_le h))
  choose e hFix hPres H hFixed hSupported hPreserves using
    fun k : J => actual_ambient_funnel_push_from_collar_preserving_core Γ (g k) (hg k) (sign k) (hs k)
      (d k) (a k) (hda k) (ha k) (hChart k) (hClosure k)
  obtain ⟨E,hAllFix,hLocal⟩ := exists_finiteDisjointPush U T e hT hDisj hFix
    (fun k q => (hPres k q).mpr) Finset.univ
  have hOutside : (⋃ k : J, k.val) = Dᶜ := by
    ext q
    constructor
    · intro h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      rw [← hSrc k] at hk
      exact connectedComponentIn_subset _ _ hk
    · intro h
      let p : ↥(Dᶜ : Set Q) := ⟨q,h⟩
      exact mem_iUnion.mpr ⟨⟨connectedComponentIn Dᶜ q,p,rfl⟩,mem_connectedComponentIn h⟩
  have hComplete : finiteAvoidingSet T Finset.univ = interior D := by
    have hU' : (⋃ k : J, T k) = (interior D)ᶜ := by
      simp_rw [hTD]
      rw [← closure_iUnion_of_finite,hOutside,closure_compl]
    ext q
    change (∀ k ∈ (Finset.univ : Finset J), q ∉ T k) ↔ q ∈ interior D
    simp only [Finset.mem_univ, true_implies]
    have hNot : (∀ k : J, q ∉ T k) ↔ q ∉ (⋃ k : J, T k) := by
      simp only [mem_iUnion,not_exists]
    rw [hNot,hU',mem_compl_iff,not_not]
  let E' := E.trans (Homeomorph.setCongr hComplete)
  refine ⟨E',?_⟩
  have hE' (q : Q) : (E' q).val = (E q).val := rfl

  let G (p : unitInterval × Q) : Q :=
    if h : ∃ k, p.2 ∈ closure (U k) then H h.choose p else p.2
  have hGOn (p : unitInterval × Q) (k : J) (hp : p.2 ∈ closure (U k)) :
      G p = H k p := by
    have h : ∃ l, p.2 ∈ closure (U l) := ⟨k,hp⟩
    have hk : h.choose = k := by
      by_contra hn
      exact disjoint_left.mp (hDisj hn) h.choose_spec hp
    simp only [G,dite_eq_left h]
    change H h.choose p = H k p
    rw [hk]
  have hGFix (p : unitInterval × Q) (hp : ∀ k, p.2 ∉ U k) : G p = p.2 := by
    by_cases h : ∃ k, p.2 ∈ closure (U k)
    · simpa only [G,dite_eq_left h] using hFixed h.choose p.1 p.2 (hp h.choose)
    · exact dite_eq_right h
  let A (k : J) : Set (unitInterval × Q) := Prod.snd ⁻¹' closure (U k)
  let B : Set (unitInterval × Q) := Prod.snd ⁻¹' (⋃ k : J, U k)ᶜ
  have hAG (k : J) : ContinuousOn G (A k) :=
    (H k).continuous_toFun.continuousOn.congr (fun p hp => hGOn p k hp)
  have hAC (k : J) : IsClosed (A k) := isClosed_closure.preimage continuous_snd
  have hGB : ContinuousOn G B := continuous_snd.continuousOn.congr (fun p hp =>
    hGFix p (fun k hk => hp (mem_iUnion.mpr ⟨k,hk⟩)))
  have hBC : IsClosed B := (isOpen_iUnion hU).isClosed_compl.preimage continuous_snd
  have hGC : ContinuousOn G (⋃ k : J, A k) := (locallyFinite_of_finite A).continuousOn_iUnion hAC hAG
  have hCC : IsClosed (⋃ k : J, A k) := isClosed_iUnion_of_finite hAC
  have hCov : (⋃ k : J, A k) ∪ B = univ := by
    ext p
    constructor
    · exact fun _ => mem_univ _
    · intro _
      by_cases h : p.2 ∈ ⋃ k : J, U k
      · obtain ⟨k,hk⟩ := mem_iUnion.mp h
        exact Or.inl (mem_iUnion.mpr ⟨k,subset_closure hk⟩)
      · exact Or.inr h
  have hCont : Continuous G := continuousOn_univ.mp (hCov ▸ hGC.union_of_isClosed hGB hCC hBC)
  refine ⟨⟨⟨G,hCont⟩,?_,?_⟩,?_⟩
  · intro q
    by_cases h : ∃ k, q ∈ closure (U k)
    · obtain ⟨k,hk⟩ := h
      exact (hGOn (0,q) k hk).trans ((H k).apply_zero q)
    · exact dite_eq_right h
  · intro q
    change G (1,q) = (E' q).val
    rw [hE']
    by_cases h : ∃ k, q ∈ closure (U k)
    · obtain ⟨k,hk⟩ := h
      exact (hGOn (1,q) k hk).trans (((H k).apply_one q).trans
        (hLocal k (Finset.mem_univ _) q hk).symm)
    · have hn (k : J) : q ∉ U k := fun hk => h ⟨k,subset_closure hk⟩
      exact (hGFix (1,q) hn).trans (hAllFix q (fun k _ => hn k)).symm

  · intro t q hq
    change G (t,q) ∈ D
    by_cases h : ∃ k, q ∈ closure (U k)
    · obtain ⟨k,hk⟩ := h
      rw [hGOn (t,q) k hk]
      by_contra hD
      have hy : H k (t,q) ∈ ⋃ l : J, l.val := hOutside.symm ▸ hD
      obtain ⟨l,hl⟩ := mem_iUnion.mp hy
      have he : l = k := by
        by_contra hne
        have hTail : H k (t,q) ∈ T l := hTD l ▸ subset_closure hl
        exact disjoint_left.mp (hDisj hne) (subset_closure (hT l hTail))
          (hSupported k t q hk)
      subst l
      have hOuter' : (j k '' {q | 0 < r k q}) = k.val := (hOuter k).trans (hSrc k)
      have hNotOwn : q ∉ (j k '' {q | 0 < r k q}) := by
        rw [hOuter', ← hSrc k]
        intro hq'
        exact connectedComponentIn_subset _ _ hq' hq
      exact hPreserves k t q hNotOwn (hOuter'.symm ▸ hl)
    · have hn (k : J) : q ∉ U k := fun hk => h ⟨k,subset_closure hk⟩
      rw [hGFix (t,q) hn]
      exact hq

theorem exists_actual_core_funnel_compression
    (hInv : Invariant Γ C₀) (hClosed : IsClosed C₀)
    (hConv : GeodesicallyConvex C₀) (hGeo : LocallyGeodesicBoundary C₀)
    (hCompact : IsCompact (boundary Γ C₀)) (o : ℍ) (ho : o ∈ interior C₀) :
    ∃ e : Q ≃ₜ interior D,
      Nonempty (ContinuousMap.Homotopy (ContinuousMap.id Q)
        ⟨fun x => (e x).val,continuous_subtype_val.comp e.continuous⟩) := by
  obtain ⟨e,H,_⟩ := exists_actual_core_funnel_compression_preserving_core
    Γ C₀ hInv hClosed hConv hGeo hCompact o ho
  exact ⟨e,⟨H⟩⟩

/-- Actual inclusion of the closed original convex core is a homotopy
equivalence with the literal complete quotient. -/
theorem exists_actual_core_homotopy_equiv
    (hInv : Invariant Γ C₀) (hClosed : IsClosed C₀)
    (hConv : GeodesicallyConvex C₀) (hGeo : LocallyGeodesicBoundary C₀)
    (hCompact : IsCompact (boundary Γ C₀)) (o : ℍ) (ho : o ∈ interior C₀) :
    Nonempty (ContinuousMap.HomotopyEquiv Q (Space Γ C₀)) := by
  obtain ⟨e,H,hKeep⟩ := exists_actual_core_funnel_compression_preserving_core
    Γ C₀ hInv hClosed hConv hGeo hCompact o ho
  let inc : C(Space Γ C₀,Q) := ⟨Subtype.val,continuous_subtype_val⟩
  let r : C(Q,Space Γ C₀) := ⟨fun x => ⟨(e x).val,interior_subset (e x).property⟩,
    (continuous_subtype_val.comp e.continuous).subtype_mk _⟩
  refine ⟨{
    toFun := r
    invFun := inc
    left_inv := ⟨H.symm⟩
    right_inv := ?_
    }⟩
  let G : C(unitInterval × Space Γ C₀,Space Γ C₀) :=
    ⟨fun p => ⟨H (p.1,p.2.val),hKeep p.1 p.2.val p.2.property⟩,
      (H.continuous_toFun.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have HG : ContinuousMap.Homotopy (ContinuousMap.id (Space Γ C₀)) (r.comp inc) := {
    toContinuousMap := G
    map_zero_left x := Subtype.ext (H.apply_zero x.val)
    map_one_left x := Subtype.ext (H.apply_one x.val)
    }
  exact ⟨HG.symm⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
