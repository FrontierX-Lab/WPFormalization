import Papers.WP.Proof.Critical.ActualTupleCut.NativeCoreBoundaries
import Papers.WP.Proof.Critical.OriginalIntersections.CutGeometry
import Papers.WP.Proof.Critical.CutBoundedComponentRealization
import Papers.WP.Proof.Critical.ActualPantsLeafTopology
import Papers.WP.Proof.Critical.PantsClusterSupportRefinement
import Math.Geometry.PoincareAreaBasic
import Papers.WP.Proof.Topology.PlanarRegions

/-! The actual supporting cut for an intersecting pair has one common
incident component and uniformly bounded Euler characteristic and perimeter. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

universe u v w z

namespace WP.V5.Stage1.FixedEnergy

open Set Finset WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.Critical.ShortConfiguration
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Stage1.ActualTupleCut WP.V5.Stage1.FinitePrimitive WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.OriginalIntersections
open scoped Classical _root_.Topology BigOperators

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : WP.External.ShortActualCutRealizationGeometry.ActualCutRealizationData
    A T AC.complete_domain)

/-- An actual geodesic piece with nonempty boundary is recorded by the
deduplicated boundary cut. Each physical edge is incident to the same piece,
including the case when two boundary sides project to that edge. -/
theorem exists_actual_intrinsic_piece_star_cut {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (Q : IntrinsicPiece (A.model g n X))
    (QD : IntrinsicRegionData (A.model g n X) Q)
    (QB : IntrinsicBoundaryData (A.model g n X) Q)
    (hUne : (Q.point '' intrinsicInterior Q.model).Nonempty)
    (hpos : 0 < Q.model.boundaries) :
    ∃ r : ℕ, 1 ≤ r ∧ ∃ κ : Fin r → H.Primitive g n X,
      ∃ o : T.Orbit g n r, ∃ hκ : T.orbitMem o X κ,
      (∑ e, H.length (κ e)) ≤ boundaryLength Q.boundary ∧
      ∃ c : Fin (T.cut o).components,
        (∀ e : Fin r, ∃ b : Fin 2, (T.cut o).edgeVertex (e,b) = c) ∧
        Q.point '' intrinsicInterior Q.model =
          ((Cuts.cut o X κ hκ).piece c).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece c).model ∧
        Q.model.negativeEuler = ((Cuts.cut o X κ hκ).piece c).model.negativeEuler := by
  let B := A.model g n X
  let hc := AC.complete_domain g n X
  let l := chosenSourceLift B.surface
  let F : Finset B.curves.Primitive := WP.V5.CarrierCut.boundaryCatalogue B Q
  have hFn : F.Nonempty := by
    have j : Fin Q.model.boundaries := ⟨0,hpos⟩
    exact ⟨_, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  have hfSimple : ∀ δ ∈ F, SimpleTrace B δ := by
    intro δ hδ
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hδ
    exact Q.boundary_simple j
  have hfDis : ∀ δ ∈ F, ∀ ε ∈ F, δ ≠ ε → Disjoint (B.curves.trace δ) (B.curves.trace ε) := by
    intro δ hδ ε hε hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hδ
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hε
    exact QB.disjoint i j hne
  obtain ⟨κ,o,hκ,hlen,hcover⟩ := exists_actual_cut_of_geodesics A T AC X F hfSimple hfDis
  let R := Cuts.cut o X κ hκ
  let U := Q.point '' intrinsicInterior Q.model
  have hfront : frontier U = ⋃ e, B.curves.trace (A.primitiveEquiv g n X (κ e)) := by
    rw [QD.frontier_image, ← boundary_catalogue_trace_union]
    ext x
    constructor
    · intro hx
      obtain ⟨δ,hδ,hxδ⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨e,he⟩ := (hcover δ).mp hδ
      exact Set.mem_iUnion.mpr ⟨e,he ▸ hxδ⟩
    · intro hx
      obtain ⟨e,he⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion₂.mpr ⟨_,(hcover _).mpr ⟨e,rfl⟩,he⟩
  have hU : U ⊆ cutComplement A κ := by
    intro x hx e he
    have hF : x ∈ frontier U := hfront.symm ▸ Set.mem_iUnion.mpr ⟨e,he⟩
    exact hF.2 (Q.image_open.interior_eq.symm ▸ hx)
  obtain ⟨c,hcImage,_⟩ := open_region_eq_actual_cut_piece R U Q.image_open
    Q.image_connected hUne hU hfront.subset
  have hstar (e : Fin F.card) : ∃ b : Fin 2, (T.cut o).edgeVertex (e,b) = c := by
    let δ := A.primitiveEquiv g n X (κ e)
    have htrace : B.curves.trace δ ⊆ ⋃ j, B.curves.trace ((R.piece c).primitiveProjection
        ((R.piece c).boundary.curve j)) := by
      have hf := hfront
      rw [hcImage, (Cuts.region o X κ hκ c).frontier_image] at hf
      rw [hf]
      intro x hx
      exact Set.mem_iUnion.mpr ⟨e,hx⟩
    let F' : Finset B.curves.Primitive := WP.V5.CarrierCut.boundaryCatalogue B (R.piece c)
    have hδ : δ ∈ F' := by
      apply primitive_mem_of_trace_subset_union B hc l F'
      rw [boundary_catalogue_trace_union]
      exact htrace
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hδ
    have hh := R.boundary_eq c j
    change (R.piece c).primitiveProjection ((R.piece c).boundary.curve j) = δ at hj
    rw [hj] at hh
    have he := (A.primitiveEquiv g n X).injective hh
    have he' := (T.orbit_injective o X κ hκ) he
    exact ⟨(R.halfSideEquiv c j).val.2, by rw [he']; exact (R.halfSideEquiv c j).property⟩
  have hlength : (∑ e, H.length (κ e)) ≤ boundaryLength Q.boundary := by
    rw [hlen]
    unfold F WP.V5.CarrierCut.boundaryCatalogue boundaryLength
    calc
      _ ≤ ∑ j, B.curves.length (Q.primitiveProjection (Q.boundary.curve j)) :=
        Finset.sum_image_le_of_nonneg (fun δ _ => (B.curves.representative δ).period_pos.le)
      _ = _ := Finset.sum_congr rfl (fun j _ => Q.length_preserved _)
  refine ⟨F.card, Finset.card_pos.mpr hFn, κ,o,hκ,hlength,c,hstar,hcImage,?_⟩
  apply negativeEuler_eq_of_area_eq
  calc
    _ = B.surface.area U := QD.area_image.symm
    _ = B.surface.area ((R.piece c).point '' intrinsicInterior (R.piece c).model) :=
      congrArg B.surface.area hcImage
    _ = _ := (Cuts.region o X κ hκ c).area_image

/-- The boundary shadows of the genuine convex support of two intersecting
primitive simple curves form an actual cut. Every physical edge of this cut
has a half-side at the same component, including repeated boundary sides. -/
theorem exists_intersecting_waist_star_cut {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (γ₀ γ₁ : H.Primitive g n X)
    (hneq : γ₀ ≠ γ₁) (hinter : ¬T.disjoint γ₀ γ₁)
    (L : ℝ) (h₀ : H.length γ₀ ≤ L) (h₁ : H.length γ₁ ≤ L)
    (hg : Nat.ceil (2 * L / Real.pi) + 3 ≤ g) :
    ∃ r : ℕ, 1 ≤ r ∧ ∃ κ : Fin r → H.Primitive g n X,
      ∃ o : T.Orbit g n r, ∃ hκ : T.orbitMem o X κ,
      (∑ e, H.length (κ e)) ≤ 4 * L ∧
      ∃ c : Fin (T.cut o).components,
        (∀ e : Fin r, ∃ b : Fin 2, (T.cut o).edgeVertex (e,b) = c) ∧
        (((Cuts.cut o X κ hκ).piece c).model.negativeEuler : ℝ) ≤ 2 * L / Real.pi ∧
        (∀ γ ∈ ({γ₀, γ₁} : Finset (H.Primitive g n X)),
          (A.model g n X).curves.trace (A.primitiveEquiv g n X γ) ⊆
            ((Cuts.cut o X κ hκ).piece c).point ''
              intrinsicInterior ((Cuts.cut o X κ hκ).piece c).model) := by
  let B := A.model g n X
  let hc := AC.complete_domain g n X
  let l := chosenSourceLift B.surface
  let p := A.primitiveEquiv g n X γ₀
  let q := A.primitiveEquiv g n X γ₁
  let s : Finset B.curves.Primitive := {p,q}
  have hpq : p ≠ q := (A.primitiveEquiv g n X).injective.ne hneq
  have hs : s.Nonempty := ⟨p, by simp [s]⟩
  have hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ := Or.inl (by simp [s, hpq])
  have hmeet : (B.curves.trace p ∩ B.curves.trace q).Nonempty := by
    apply not_disjoint_iff_nonempty_inter.mp
    exact fun h => hinter ((AC.disjoint_iff g n X γ₀ γ₁ hneq).mpr h)
  have hconn : IsPreconnected (carrier B s) := by
    have he : carrier B s = B.curves.trace p ∪ B.curves.trace q := by
      ext x
      simp only [carrier, mem_iUnion, s, Finset.mem_insert, Finset.mem_singleton,
        exists_prop, mem_union]
      constructor
      · rintro ⟨δ, rfl | rfl, hδ⟩
        · exact Or.inl hδ
        · exact Or.inr hδ
      · rintro (hx | hx)
        · exact ⟨p, Or.inl rfl, hx⟩
        · exact ⟨q, Or.inr rfl, hx⟩
    rw [he]
    obtain ⟨x,hxp,hxq⟩ := hmeet
    exact IsPreconnected.union x hxp hxq (primitive_trace_preconnected B p)
      (primitive_trace_preconnected B q)
  let S := (originalSupportingPieces B hc l).support s hs hconn hNon
  have hsum : (∑ δ ∈ s, B.curves.length δ) ≤ 2 * L := by
    have hp : B.curves.length p ≤ L := (A.length_eq g n X γ₀).trans_le h₀
    have hq : B.curves.length q ≤ L := (A.length_eq g n X γ₁).trans_le h₁
    change (∑ δ ∈ ({p,q} : Finset B.curves.Primitive), B.curves.length δ) ≤ 2 * L
    rw [Finset.sum_pair hpq]
    linarith
  have hSbudget : (S.piece.model.negativeEuler : ℝ) ≤ 2 * L / Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).mpr
    simpa only [mul_comm] using
      (supporting_catalogue_area_euler B hc l s hs hconn hNon S).2.1.trans hsum
  have hpos := supporting_boundaries_pos_of_euler_lt B hc s hs S
    (hSbudget.trans_lt (euler_lt_of_large_genus A X _ hg))
  have hUne := (supporting_carrier_nonempty s hs).mono (supporting_carrier_subset_image S)
  obtain ⟨r,hr,κ,o,hκ,hlen,c,hstar,hcImage,he⟩ :=
    exists_actual_intrinsic_piece_star_cut A T AC Cuts X S.piece S.region S.boundary hUne hpos
  have hlength : (∑ e, H.length (κ e)) ≤ 4 * L :=
    hlen.trans ((originalSupportingPieces_boundaryLength_le B hc l s hs hconn hNon).trans
      (by linarith))
  refine ⟨r,hr,κ,o,hκ,hlength,c,hstar,?_,?_⟩
  · rwa [←he]
  · intro γ hγ
    rw [←hcImage]
    apply S.contains
    rcases Finset.mem_insert.mp hγ with h | h
    · subst γ
      simp [s,p]
    · rw [Finset.mem_singleton] at h
      subst γ
      simp [s,q]


open MeasureTheory WP.RandomGeometry WP.Critical.PantsCluster
open WP.External.ShortBorderedLoopGeometry WP.External.PlanarJordanGeometry
open WP.External.PlanarRegionGeometry WP.External.ShortBorderedPeripheralGeometry
open scoped UpperHalfPlane ENNReal

private theorem area_pos_of_open_complete (S : QuotientSurface.{u}) (hc : S.domain = univ)
    {U : Set S.Point} (hU : IsOpen U) (hne : U.Nonempty) : 0 < S.area U := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨z,_,rfl⟩ := S.surjective_on_domain p
  obtain ⟨r,hr,_,_,harea⟩ := S.local_area z (by simp [hc])
  obtain ⟨s,hs,hsub⟩ := Metric.isOpen_iff.mp (hU.preimage (S.continuous_project hc)) z hp
  let t := min s r
  have ht : 0 < t := lt_min hs hr
  have hsubr := Metric.ball_subset_ball (x := z) (min_le_right s r)
  have htarea := harea (Metric.ball z t) hsubr Metric.isOpen_ball.measurableSet
  have hLower := (WP.Geometry.HyperbolicArea.volume_ball_pos_lt_top z t ht).1
  rw [←htarea] at hLower
  exact hLower.trans_le
    (measure_mono (Set.image_subset_iff.mpr ((Metric.ball_subset_ball (min_le_left s r)).trans hsub)))

/-- An actual cut component containing the whole of a two-cusp pants waist
in its open interior has area greater than the pair of pants. Its area
contains the one-cut pants side, and also a positive open portion of the
opposite side. In particular a component supporting intersecting pants
waists has complexity at least two. -/
theorem actual_cut_component_complexity_ge_two_of_pants_waist
    (BG : ∀ (B : BorderedGeometry.{u,w}) (R : BoundaryRealization B),
      (intrinsicInterior B).Nonempty → PrimitiveBoundaryClassics B R ∧
        Nonempty (BorderedLoopStraighteningClassics B R) ∧
        Nonempty (BorderedPeripheralClassics B R))
    {g n r : ℕ} (X : G.Moduli g n (fun _ => 0)) (hg : 1 ≤ g)
    {κ : Fin r → H.Primitive g n X} {o : T.Orbit g n r} (hκ : T.orbitMem o X κ)
    (c : Fin (T.cut o).components) (γ : H.Primitive g n X)
    (labels : Finset (Fin n)) (hlabels : labels.card = 2) (hpants : H.planarSide γ = some labels)
    (htrace : (A.model g n X).curves.trace (A.primitiveEquiv g n X γ) ⊆
      ((Cuts.cut o X κ hκ).piece c).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece c).model) :
    2 ≤ WP.complexity ((T.cut o).genus c) ((T.cut o).boundaryCount c) := by
  let B := A.model g n X
  let R := Cuts.cut o X κ hκ
  let W := (R.piece c).point '' intrinsicInterior (R.piece c).model
  let one : Fin 1 → H.Primitive g n X := fun _ => γ
  obtain ⟨o₁,h₁,_⟩ := T.orbit_partition X one
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => H.planar_simple γ labels hpants)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  let R₁ := Cuts.cut o₁ X one h₁
  obtain ⟨p,hp⟩ := planar_two_cusp_leaf (T.cut o₁) (T.cut_stable o₁) 0 labels
    ((T.planarSide_iff o₁ X one h₁ hg 0 labels).mp hpants) hlabels
  have hpTop := actual_pants_leaf_hasPantsTopology A T AC Cuts o₁ X one h₁ 0 p hp
  let leaf : Fin 1 → Fin (T.cut o₁).components := fun _ => p
  have hleaf (i : Fin 1) : PantsLeafData (T.cut o₁) i (leaf i) := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hp
  let q := pantsLeafRoot (T.cut o₁) leaf 0
  have hqp : q ≠ p := pantsLeafRoot_ne_leaf_self (T.cut o₁) leaf hleaf 0
  let U := (R₁.piece p).point '' intrinsicInterior (R₁.piece p).model
  let V := (R₁.piece q).point '' intrinsicInterior (R₁.piece q).model
  have hWcut : W ⊆ cutComplement A κ := by
    intro x hx
    change x ∈ (R.piece c).point '' intrinsicInterior (R.piece c).model at hx
    rw [R.image_eq] at hx
    exact hx.choose
  have hWfront : frontier W ⊆ ⋃ e, B.curves.trace (A.primitiveEquiv g n X (κ e)) := by
    rw [(Cuts.region o X κ hκ c).frontier_image]
    intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    rw [R.boundary_eq c j] at hj
    exact Set.mem_iUnion.mpr ⟨_,hj⟩
  obtain ⟨BC,LS,PP⟩ := BG (R₁.piece p).model (R₁.piece p).boundary
    (cut_piece_intrinsicInterior_nonempty R₁ p)
  have hUavoids (e : Fin r) :
      Disjoint U (B.curves.trace (A.primitiveEquiv g n X (κ e))) := by
    have hneq : κ e ≠ γ := by
      intro he
      obtain ⟨x,hx⟩ := WP.Critical.ShortConfiguration.primitive_trace_nonempty B (A.primitiveEquiv g n X γ)
      exact hWcut (htrace hx) e (he.symm ▸ hx)
    have hdis : Disjoint (B.curves.trace (A.primitiveEquiv g n X (κ e)))
        (B.curves.trace (A.primitiveEquiv g n X γ)) := by
      apply Set.disjoint_left.mpr
      intro x hx hxγ
      exact hWcut (htrace hxγ) e hx
    exact actual_one_cut_pants_avoids_disjoint_simple A T AC R₁ p hpTop BC LS.some
      WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics PP.some
      (κ e) (T.orbit_simple o X κ hκ e)
      (Or.inr ((AC.disjoint_iff g n X (κ e) γ hneq).mpr hdis))
  have hUf : frontier U = B.curves.trace (A.primitiveEquiv g n X γ) :=
    actual_one_cut_pants_frontier A T R₁ p hpTop (Cuts.region o₁ X one h₁ p)
  have hVf : B.curves.trace (A.primitiveEquiv g n X γ) ⊆ frontier V := by
    obtain ⟨b,hb⟩ : ∃ b : Fin 2, (T.cut o₁).edgeVertex (0,b) = q := by
      rcases pantsLeaf_endpoints (T.cut o₁) leaf hleaf 0 with h | h
      · exact ⟨0,h.1⟩
      · exact ⟨1,h.2⟩
    let j := (R₁.halfSideEquiv q).symm ⟨(0,b),hb⟩
    have hj : (R₁.halfSideEquiv q j).val.1 = 0 := by simp [j]
    rw [(Cuts.region o₁ X one h₁ q).frontier_image]
    intro x hx
    refine Set.mem_iUnion.mpr ⟨j,?_⟩
    rw [R₁.boundary_eq q j,hj]
    exact hx
  obtain ⟨x,hx⟩ := WP.Critical.ShortConfiguration.primitive_trace_nonempty B (A.primitiveEquiv g n X γ)
  have hxW : x ∈ W := htrace hx
  have hWU : (W ∩ U).Nonempty := mem_closure_iff.mp ((hUf.symm ▸ hx).1)
    W (R.piece c).image_open hxW
  have hWV : (W ∩ V).Nonempty := mem_closure_iff.mp ((hVf hx).1)
    W (R.piece c).image_open hxW
  have hUW : U ⊆ W := by
    apply preconnected_subset_open_of_frontier_avoid W U (R.piece c).image_open
      (R₁.piece p).image_connected
    · apply Set.disjoint_left.mpr
      intro y hy hF
      obtain ⟨e,he⟩ := Set.mem_iUnion.mp (hWfront hF)
      exact Set.disjoint_left.mp (hUavoids e) hy he
    · simpa only [inter_comm] using hWU
  have hYopen : IsOpen (W ∩ V) := (R.piece c).image_open.inter (R₁.piece q).image_open
  have hYpos := area_pos_of_open_complete B.surface (AC.complete_domain g n X) hYopen hWV
  have hdis : Disjoint U (W ∩ V) := by
    apply Disjoint.mono_right inter_subset_right
    exact cutComponent_interior_images_disjoint A R₁ p q hqp.symm
  have hUfinite : B.surface.area U ≠ ⊤ :=
    ne_top_of_le_ne_top B.surface.finite_area (measure_mono (subset_univ U))
  have hlt : B.surface.area U < B.surface.area W := by
    calc
      _ < B.surface.area (U ∪ (W ∩ V)) := by
        rw [measure_union hdis hYopen.measurableSet]
        exact ENNReal.lt_add_right hUfinite hYpos.ne'
      _ ≤ _ := measure_mono (union_subset hUW inter_subset_left)
  have hEuler : (R₁.piece p).model.negativeEuler = 1 := by
    rw [cutComponent_negativeEuler_eq_complexity R₁ p,
      pantsLeaf_boundaryCount (T.cut o₁) 0 p hp, hp.genus_zero]
    decide
  have hReal := (ENNReal.toReal_lt_toReal hUfinite
    (ne_top_of_le_ne_top B.surface.finite_area (measure_mono (subset_univ W)))).mpr hlt
  rw [(Cuts.region o₁ X one h₁ p).area_image, (Cuts.region o X κ hκ c).area_image,
    (R₁.piece p).model.gauss_bonnet, (R.piece c).model.gauss_bonnet, hEuler] at hReal
  simp only [Nat.cast_one, mul_one, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi * ((R.piece c).model.negativeEuler : ℝ))] at hReal
  have hn : 1 < (R.piece c).model.negativeEuler := by
    exact_mod_cast (show (1 : ℝ) < ((R.piece c).model.negativeEuler : ℝ) by
      nlinarith [Real.pi_pos])
  rw [←cutComponent_negativeEuler_eq_complexity R c]
  omega

end WP.V5.Stage1.FixedEnergy
