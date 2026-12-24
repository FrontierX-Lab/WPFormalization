import Papers.WP.Proof.Geometry.ActualCoreFunnelCylinder
import Papers.WP.Proof.Geometry.ActualConvexBoundaryComponents

/-! Closed physical funnel pieces retain their exact primitive boundary
and relative quotient topology. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open Axial Classification CyclicCoordinates PrimitiveAxisBridge WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Stage1.MarkedQuotientTransport

variable (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C)

/-- The closure adds precisely the genuine geodesic wall. -/
theorem closure_wallOutside (i : BoundaryWall C) :
    closure (wallOutside C o ho i) = wallOutside C o ho i ∪ i.val := by
  have h := wallOutside_frontier C o ho i
  rw [frontier,(isOpen_wallOutside C o ho i).interior_eq] at h
  rw [← h]
  ext z
  constructor
  · intro hz
    by_cases hu : z ∈ wallOutside C o ho i
    · exact Or.inl hu
    · exact Or.inr ⟨hz,hu⟩
  · rintro (hz | hz)
    · exact subset_closure hz
    · exact hz.1

private theorem closure_wallOutside_subset_not_interior (hconv : GeodesicallyConvex C)
    (i : BoundaryWall C) : closure (wallOutside C o ho i) ⊆ (interior C)ᶜ :=
  closure_minimal
    (fun _ hx hi => Set.disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho i) hx
      (interior_subset hi)) isOpen_interior.isClosed_compl

/-- The closed funnel is relatively open among all exterior and frontier
points. At an attaching point this uses the genuine local wall germ. -/
theorem closed_wallOutside_open_relative (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (i : BoundaryWall C) :
    IsOpen (Subtype.val ⁻¹' closure (wallOutside C o ho i) : Set (↥((interior C)ᶜ))) := by
  let U := wallOutside C o ho i
  have hLocal (x : ℍ) (hx : x ∈ closure U) :
      ∃ V : Set ℍ, IsOpen V ∧ x ∈ V ∧ V ∩ (interior C)ᶜ ⊆ closure U := by
    by_cases hxU : x ∈ U
    · exact ⟨U,isOpen_wallOutside C o ho i,hxU,fun _ hy => subset_closure hy.1⟩
    let P := wallFrame C o ho i
    have hEq : range (conjugateAxis P) = i.val := (wallFrame_spec C o ho i).1
    have hxI : x ∈ i.val := by
      have h := (closure_wallOutside C o ho i).subset hx
      exact h.resolve_left hxU
    have hxC : x ∈ C := hc.frontier_subset (i.property.choose_spec.2 hxI)
    obtain ⟨s,hs⟩ := hEq.symm ▸ hxI
    have hP : range (conjugateAxis P) ⊆ frontier C := hEq ▸ i.property.choose_spec.2
    obtain ⟨W,hW,hsW,hWall⟩ := boundaryLine_local C hgeo P hP s
    have hxW : x ∈ W := hs ▸ hsW
    let : LocallyConnectedSpace ℍ := klein_chart_openEmbedding.locallyConnectedSpace
    obtain ⟨V,hVW,hV,hxV,hConn⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance x W (hW.mem_nhds hxW)
    have hFront (y : ℍ) (hyV : y ∈ V) (hyFront : y ∈ frontier C) : y ∈ i.val :=
      hEq ▸ ((hWall.subset ⟨hVW hyV,hyFront⟩).2)
    refine ⟨V,hV,hxV,?_⟩
    rintro y ⟨hyV,hy⟩
    by_cases hyC : y ∈ C
    · have hyF : y ∈ frontier C := hc.frontier_eq.symm ▸ ⟨hyC,hy⟩
      exact (closure_wallOutside C o ho i).symm ▸ Or.inr (hFront y hyV hyF)
    obtain ⟨j,hj⟩ := outside_covered_by_walls C hc hgeo o ho y hyC
    by_cases hej : j = i
    · apply subset_closure
      simpa only [hej] using hj
    let T := wallOutside C o ho j
    have hD : Disjoint T (closure T)ᶜ :=
      Set.disjoint_left.mpr (fun _ ht hn => hn (subset_closure ht))
    have hSub : V ⊆ T ∪ (closure T)ᶜ := by
      intro z hzV
      by_cases hz : z ∈ closure T
      · left
        by_contra hzT
        have hf : z ∈ frontier T := by
          rw [frontier,(isOpen_wallOutside C o ho j).interior_eq]
          exact ⟨hz,hzT⟩
        have hzJ := (wallOutside_frontier C o ho j).subset hf
        have hzF := j.property.choose_spec.2 hzJ
        exact Set.disjoint_left.mp (boundaryWall_disjoint C hgeo i j (Ne.symm hej))
          (hFront z hzV hzF) hzJ
      · exact Or.inr hz
    rcases hConn.isPreconnected.subset_or_subset (isOpen_wallOutside C o ho j)
        isClosed_closure.isOpen_compl hD hSub with h | h
    · exact False.elim (Set.disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho j) (h hxV) hxC)
    · exact False.elim ((h hyV) (subset_closure hj))
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨V,hV,hxV,hsub⟩ := hLocal x.val hx
  apply Filter.mem_of_superset ((hV.preimage continuous_subtype_val).mem_nhds hxV)
  exact fun y hy => hsub ⟨hy,y.property⟩

/-- Restricting the actual orbit projection to one closed funnel remains
an open quotient map onto the exact relative image. -/
theorem closed_wallOutside_imageProjection_openQuotient
    (G : Subgroup SL(2, ℝ)) (hInv : Invariant G C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C) (i : BoundaryWall C) :
    IsOpenQuotientMap (imageProjection (OrbitSurface.projection G)
      (closure (wallOutside C o ho i))) := by
  let A := closure (wallOutside C o ho i)
  let π := OrbitSurface.projection G
  let Y := π '' A
  let S := π ⁻¹' Y
  have hAS : A ⊆ S := fun x hx => ⟨x,hx,rfl⟩
  have hSC : S ⊆ (interior C)ᶜ := by
    rintro x ⟨z,hz,hπ⟩ hxInt
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff G x z).mp hπ.symm
    have hzInt := hg ▸ invariant_interior_smul G C hInv g x hxInt
    exact (closure_wallOutside_subset_not_interior C o ho hconv i hz) hzInt
  have hRel : IsOpen (Subtype.val ⁻¹' A : Set S) :=
    (closed_wallOutside_open_relative C o ho hc hconv hgeo i).preimage
      (Topology.IsEmbedding.inclusion hSC).continuous
  let E := Topology.IsOpenEmbedding.inclusion hAS hRel
  let H := (OrbitSurface.isOpenQuotientMap_projection G).restrictPreimage Y
  refine ⟨?_,H.continuous.comp E.continuous,H.isOpenMap.comp E.isOpenMap⟩
  rintro ⟨y,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

/-- Distinct physical funnel closures are disjoint, including their full attaching walls. -/
theorem closure_wallOutside_pairwise_disjoint (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) :
    Pairwise (fun i j => Disjoint (closure (wallOutside C o ho i)) (closure (wallOutside C o ho j))) := by
  intro i j hij
  rw [closure_wallOutside C o ho i,closure_wallOutside C o ho j]
  have hI : i.val ⊆ C := fun _ h => hc.frontier_subset (i.property.choose_spec.2 h)
  have hJ : j.val ⊆ C := fun _ h => hc.frontier_subset (j.property.choose_spec.2 h)
  refine (Disjoint.union_left ?_ ?_)
  · exact (wallOutside_pairwise_disjoint C hc hconv hgeo o ho hij).union_right
      ((wallOutside_disjoint_domain C hconv o ho i).mono_right hJ)
  · exact ((wallOutside_disjoint_domain C hconv o ho j).symm.mono_left hI).union_right
      (boundaryWall_disjoint C hgeo i j hij)

variable (G : Subgroup SL(2, ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]
variable (hInv : Invariant G C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
variable (hgeo : LocallyGeodesicBoundary C)

include hInv hc hconv hgeo in
set_option maxHeartbeats 900000 in
-- The two quotient fibres retain the literal matrix action and its subgroup restriction.
/-- The original closed-funnel quotient fibres include the full attaching
primitive circle and no other original deck identifications. -/
theorem closed_wallOutside_projection_eq_iff_zpower
    (i : BoundaryWall C) (u : WP.External.HyperbolicPacking.PrimitiveAxis (DeckGroup G) univ)
    (hu : range u.axis = i.val) {x y : ℍ}
    (hx : x ∈ closure (wallOutside C o ho i)) (hy : y ∈ closure (wallOutside C o ho i)) :
    OrbitSurface.projection G x = OrbitSurface.projection G y ↔
      ∃ n : ℤ, (((deckEquiv G).symm u.deck : G) : SL(2, ℝ)) ^ n • x = y := by
  constructor
  · intro he
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff G x y).mp he
    let j := wallTranslate G C hInv g i
    let M : ℍ ≃ₜ ℍ := Homeomorph.smul (g : SL(2, ℝ))
    have hImage : M '' wallOutside C o ho i = wallOutside C o ho j := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact (wallOutside_covariant G C hInv hconv o ho g i w).mpr hw
      · intro hz
        refine ⟨M.symm z,(wallOutside_covariant G C hInv hconv o ho g i (M.symm z)).mp ?_,
          M.apply_symm_apply z⟩
        change M (M.symm z) ∈ wallOutside C o ho j
        rwa [M.apply_symm_apply]
    have hImageClosed : M '' closure (wallOutside C o ho i) = closure (wallOutside C o ho j) := by
      rw [M.image_closure,hImage]
    have hyj : y ∈ closure (wallOutside C o ho j) := hImageClosed ▸ ⟨x,hx,hg⟩
    have hij : j = i := by
      by_contra hn
      exact Set.disjoint_left.mp (closure_wallOutside_pairwise_disjoint C o ho hc hconv hgeo hn) hyj hy
    have hAxis (t : ℝ) : (g : SL(2, ℝ)) • u.axis t ∈ range u.axis := by
      rw [hu,← hij]
      exact mem_image_of_mem _ (hu ▸ mem_range_self t)
    obtain ⟨n,hn⟩ := primitive_axis_stabilizer_eq_zpower G u g hAxis
    change (g : SL(2, ℝ)) • x = y at hg
    exact ⟨n,by simpa only [hn,Subgroup.coe_zpow] using hg⟩
  · rintro ⟨n,hn⟩
    apply (OrbitSurface.projection_eq_iff G x y).mpr
    refine ⟨((deckEquiv G).symm u.deck : G)^n,?_⟩
    change ((↑(((deckEquiv G).symm u.deck : G) ^ n) : SL(2, ℝ))) • x = y
    rw [Subgroup.coe_zpow]
    exact hn

include hInv hc hconv hgeo in
/-- The actual closed outside halfplane is identified with the closed
piece of the literal cyclic quotient, including the attaching wall. -/
theorem actual_closed_wallOutside_quotient_homeomorph
    (i : BoundaryWall C) (u : WP.External.HyperbolicPacking.PrimitiveAxis (DeckGroup G) univ)
    (hu : range u.axis = i.val) :
    let K := Subgroup.zpowers (((deckEquiv G).symm u.deck : G) : SL(2, ℝ))
    let U := closure (wallOutside C o ho i)
    ∃ E : (OrbitSurface.projection K '' U) ≃ₜ (OrbitSurface.projection G '' U),
      ∀ x : U, (E (imageProjection (OrbitSurface.projection K) U x)).val =
        OrbitSurface.projection G x.val := by
  let d : G := (deckEquiv G).symm u.deck
  let K := Subgroup.zpowers (d : SL(2, ℝ))
  let U := closure (wallOutside C o ho i)
  have hKG : K ≤ G := Subgroup.zpowers_le.mpr d.property
  have hK : Invariant K C := fun g => hInv ⟨g.val,hKG g.property⟩
  let p := imageProjection (OrbitSurface.projection K) U
  let q := imageProjection (OrbitSurface.projection G) U
  have hp := closed_wallOutside_imageProjection_openQuotient C o ho K hK hc hconv hgeo i
  have hq := closed_wallOutside_imageProjection_openQuotient C o ho G hInv hc hconv hgeo i
  have hFib (x y : U) : p x = p y ↔ q x = q y := by
    rw [Subtype.mk_eq_mk,Subtype.mk_eq_mk]
    change OrbitSurface.projection K x.val = OrbitSurface.projection K y.val ↔
      OrbitSurface.projection G x.val = OrbitSurface.projection G y.val
    rw [closed_wallOutside_projection_eq_iff_zpower C o ho G hInv hc hconv hgeo i u hu x.property y.property,
      OrbitSurface.projection_eq_iff]
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp b.property
      refine ⟨n,?_⟩
      change (b : SL(2, ℝ)) • x.val = y.val at hb
      change (d : SL(2, ℝ)) ^ n • x.val = y.val
      rw [hn]
      exact hb
    · rintro ⟨n,hn⟩
      exact ⟨⟨(d : SL(2, ℝ)) ^ n,Subgroup.zpow_mem_zpowers _ _⟩,hn⟩
  let hker : Quotient (Setoid.ker p) ≃ₜ Quotient (Setoid.ker q) :=
    Homeomorph.Quotient.congrRight hFib
  let p₀ : C(U,OrbitSurface.projection K '' U) := ⟨p,hp.continuous⟩
  let q₀ : C(U,OrbitSurface.projection G '' U) := ⟨q,hq.continuous⟩
  have hp₀ : Topology.IsQuotientMap p₀ := hp.isQuotientMap
  have hq₀ : Topology.IsQuotientMap q₀ := hq.isQuotientMap
  let P := hp₀.homeomorph
  let Q := hq₀.homeomorph
  refine ⟨P.symm.trans (hker.trans Q),fun x => ?_⟩
  change (Q (hker (P.symm (p x)))).val = _
  have hx : P (Quotient.mk (Setoid.ker p) x) = p x := rfl
  rw [← hx,P.symm_apply_apply]
  rfl

include hInv hc hconv hgeo in
/-- The actual closed funnel attaches at the original primitive circle
and has the entire genuine radial half-cylinder. -/
theorem actual_wallOutside_closed_cylinder
    (i : BoundaryWall C) (u : WP.External.HyperbolicPacking.PrimitiveAxis (DeckGroup G) univ)
    (hu : range u.axis = i.val) :
    let d := (((deckEquiv G).symm u.deck : G) : SL(2, ℝ))
    let U := closure (wallOutside C o ho i)
    ∃ (hd : 2 < |Matrix.trace d.val|)
      (E : (OrbitSurface.projection G '' U) ≃ₜ (Ici (0 : ℝ) × AddCircle (translationLength d))),
      ∀ x : U, ((E (imageProjection (OrbitSurface.projection G) U x)).1.val = 0 ↔
          x.val ∈ i.val) ∧
        ((E (imageProjection (OrbitSurface.projection G) U x)).2 =
          (((coordinates d hd x.val).2 : ℝ) : AddCircle (translationLength d))) := by
  let g : G := (deckEquiv G).symm u.deck
  let d : SL(2, ℝ) := g
  let K := Subgroup.zpowers d
  let U := closure (wallOutside C o ho i)
  have hDeck : u.deck = deckEquiv G g := ((deckEquiv G).apply_symm_apply u.deck).symm
  let hd : 2 < |Matrix.trace d.val| := representedAxis_hyperbolic G u g hDeck
  let P := conjugator d hd
  have hP : range (conjugateAxis P) = i.val :=
    (representedAxis_range_eq G u g hd hDeck).symm.trans hu
  obtain ⟨s,hs,hOpen⟩ := wallOutside_coordinateSign C o ho i d hd hP
  have hZero (x : ℍ) : x ∈ i.val ↔ s * (coordinates d hd x).1 = 0 := by
    rw [← hP,frame_axis_iff]
    change (P⁻¹ • x).re = 0 ↔ s * ((P⁻¹ • x).re / (P⁻¹ • x).im) = 0
    rw [mul_eq_zero,or_iff_right hs,div_eq_zero_iff,or_iff_left (P⁻¹ • x).im_ne_zero]
  have hClosed (x : ℍ) : x ∈ U ↔ s * (coordinates d hd x).1 ∈ Ici 0 := by
    change x ∈ closure (wallOutside C o ho i) ↔ 0 ≤ s * (coordinates d hd x).1
    rw [closure_wallOutside C o ho i,mem_union,hOpen x,hZero x,le_iff_lt_or_eq]
    rw [eq_comm (a := (0 : ℝ))]
  obtain ⟨N,hN⟩ := cyclicRadialCylinderHomeomorph d hd s hs (Ici 0) U hClosed
  obtain ⟨F,hF⟩ := actual_closed_wallOutside_quotient_homeomorph C o ho G hInv hc hconv hgeo i u hu
  let E := F.symm.trans N
  refine ⟨hd,E,fun x => ?_⟩
  have he : F (imageProjection (OrbitSurface.projection K) U x) =
      imageProjection (OrbitSurface.projection G) U x := Subtype.ext (hF x)
  change (((N (F.symm (imageProjection (OrbitSurface.projection G) U x))).1.val = 0) ↔
    x.val ∈ i.val) ∧
    (N (F.symm (imageProjection (OrbitSurface.projection G) U x))).2 =
      (((coordinates d hd x.val).2 : ℝ) : AddCircle (translationLength d))
  rw [←he,F.symm_apply_apply,(hN x).1]
  exact ⟨(hZero x.val).symm,(hN x).2⟩

end WP.Geometry.HyperbolicModel.ConvexDomain
