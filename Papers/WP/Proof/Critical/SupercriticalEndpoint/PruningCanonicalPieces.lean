import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAllPieces

/-! Realize the (Q.5) geometric input on the canonical finite-cut pieces
belonging to the caller's original lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.EndpointCuts

open Set Filter MeasureTheory WP.External WP.V5.CommonBoundary WP.V5.EndpointWaists
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.LeafNeighborhood WP.V5.PreassignedCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Critical.ShortConfiguration WP.Critical.PantsCluster WP.RandomGeometry.PlanarCut
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

universe u v w z

section Canonical

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)} {o : T.Orbit g n r}
  {f : Fin r → H.Primitive g n X} (ho : T.orbitMem o X f)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X f
local notation "HS₀" => physicalCut_simple A T AC o X f ho
local notation "HD₀" => physicalCut_disjoint A T AC o X f ho
local notation "F" =>
  cutClasses (BorderedGeometry.surface (A.model g n X)) hc
    (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "R" => Cuts.cut o X f ho
local notation "native" =>
  WP.V5.Stage1.IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀

set_option maxHeartbeats 2000000 in
-- The same ordered cut occurs in both the native and the original component records.
/-- Transfer the root fill-back estimate and the individual nonroot
length bounds to the canonical components of the actual SL lift. -/
theorem native_pruning_piece_boundary_and_ratio_of_nonroot_length
    (hg : 1 ≤ g)
    (root : Fin (T.cut o).components) (side : Fin r → Finset (Fin (T.cut o).components))
    (hside : ∀ e, (T.cut o).IsSide e (side e)) (hroot : ∀ e, root ∉ side e)
    {K u δ : ℝ} (hu : 0 ≤ u) (hK : 0 ≤ K) (hδ : 2 * Real.pi * u * K < δ)
    (hcover : ∀ γ ∈ pruningWaists X δ, γ ∈ range f) (hshort : ∀ e, H.length (f e) ≤ δ)
    (hQ₁ : X ∉ physicalCommonBoundaryCompetingEvent A g n u)
    (hQ₄ : X ∉ qLongWaistEvent H g n K u)
    (harea : ∀ j, j ≠ root →
      ((R).piece j).model.surface.area univ ≤ ENNReal.ofReal (2 * Real.pi * K))
    (hNoShort : ∀ j, j ≠ root → ∀ β : ((R).piece j).model.curves.Primitive,
      SimpleTrace ((R).piece j).model β →
      ((R).piece j).model.curves.trace β ⊆ intrinsicInterior ((R).piece j).model →
      ((R).piece j).model.curves.length β ≤ δ → False)
    (j : Fin (T.cut o).components) :
    ∃ (x : ℍ) (hx : x ∈ cutOpen l.group F),
      sourceImage B hc l F x = pruningPieceInterior R j ∧
      (∀ k, (native x hx).model.curves.length ((native x hx).boundary.curve k) ≤ δ) ∧
      ENNReal.ofReal u ≤ internalCommonBoundaryInfimum (native x hx) := by
  obtain ⟨x, hx, hY, ⟨e⟩⟩ := exists_original_component_native_completion A T AC Cuts o X f ho l j
  let Q := native x hx
  have hcuts (k : Fin r) : ∃ U, (T.cut o).IsSide k U := ⟨side k, hside k⟩
  have hEmbR := planar_cut_piece_closed_embedding A T AC Cuts ho j hcuts
  have hpoint : Q.point = ((R).piece j).point ∘ e.point := funext fun p => (e.ambient p).symm
  have hEmbQ : _root_.Topology.IsClosedEmbedding Q.point := by
    rw [hpoint]
    exact hEmbR.comp e.point.toHomeomorph.isClosedEmbedding
  have hQY : Q.point '' intrinsicInterior Q.model = pruningPieceInterior R j := by
    dsimp only [Q, WP.V5.Stage1.IntrinsicULift.sourceFiniteCutPiece]
    rw [WP.V5.Stage1.IntrinsicULift.sourcePiece_image]
    let HF := source_lift_finite_area (B).surface hc l
    let HS := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple
      (B).surface hc (B).curves l F₀ HS₀
    let HD := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint
      (B).surface hc (B).curves l F₀ HD₀
    change sourceIsometry (B).surface hc l ''
      (closedPieceAmbientMap l.group F x '' intrinsicInterior
        (OriginalBD.borderedGeometry l.group F x hx HF HS HD)) = _
    rw [IntrinsicBoundary.ambient_image_interior]
    exact hY
  have hregion : IntrinsicRegionData B Q :=
    WP.V5.Stage1.IntrinsicULift.sourceFiniteCutPiece_region B hc l F₀ HS₀ HD₀ x hx
  refine ⟨x, hx, hY, ?_, ?_⟩
  · intro k
    change Q.model.curves.length (Q.boundary.curve k) ≤ δ
    rw [← Q.length_preserved, native_completion_slot_label A T AC Cuts o X f ho l j x hx e k,
      (R).boundary_eq, A.length_eq]
    exact hshort _
  by_cases hj : j = root
  · subst j
    apply ofReal_le_internalCommonBoundaryInfimum Q hu
    intro m hm β hs hd hint htwo hfront hareaSmall
    have hrange := WP.V5.Stage1.CutNeighborhood.intrinsic_point_range_eq_closure_interior Q hregion
    apply no_cut_on_pruning_representation_of_ambient_area_bounds A T AC Cuts hg hm ho
      root side hside hroot hu hδ hcover hQ₁ hQ₄ Q hEmbQ hQY hrange β hs hd hint htwo hfront
    intro c
    have hm := native_source_cut_area_le_image B hc l F₀ HS₀ HD₀ x hx hEmbQ
      (internalPruningSide Q β c)
    refine (hareaSmall c).trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ?_ hm) hu)
    exact ne_of_lt ((measure_mono (subset_univ _)).trans_lt
      (lt_top_iff_ne_top.mpr (B).surface.finite_area))
  · have htotal : Q.model.surface.area univ ≤ ENNReal.ofReal (2 * Real.pi * K) := by
      rw [← hregion.area_image, hQY]
      change (B).surface.area (((R).piece j).point '' intrinsicInterior ((R).piece j).model) ≤ _
      rw [(Cuts.region o X f ho j).area_image]
      exact harea j hj
    have hsmall : u * (2 * Real.pi * K) ≤ δ := by
      calc
        u * (2 * Real.pi * K) = 2 * Real.pi * u * K := by ring
        _ ≤ δ := hδ.le
    refine ofReal_le_internalCommonBoundaryInfimum_of_area_and_length Q hu hK hsmall htotal ?_
    intro β hs hint
    apply lt_of_not_ge
    intro hlen
    let γ := Q.primitiveProjection β
    have hγ : (B).curves.trace γ ⊆
        ((R).piece j).point '' intrinsicInterior ((R).piece j).model := by
      change (B).curves.trace γ ⊆ pruningPieceInterior R j
      rw [show (B).curves.trace γ = Q.point '' Q.model.curves.trace β from
        intrinsicPiece_trace_projection Q β, ← hQY]
      exact image_mono hint
    obtain ⟨β', hproj, hs', hlen'⟩ :=
      intrinsicPiece_exists_simple_lift ((R).piece j) γ hγ
        (interior_primitive_projection_simple Q β hs hint)
    have hint' : ((R).piece j).model.curves.trace β' ⊆ intrinsicInterior ((R).piece j).model := by
      intro p hp
      have him : ((R).piece j).point p ∈ (B).curves.trace γ := by
        rw [← hproj, intrinsicPiece_trace_projection ((R).piece j) β']
        exact mem_image_of_mem _ hp
      obtain ⟨q, hq, heq⟩ := hγ him
      exact (hEmbR.injective heq) ▸ hq
    apply hNoShort j hj β' hs' hint'
    rw [hlen', Q.length_preserved β]
    exact hlen

set_option maxHeartbeats 2000000 in
-- The same ordered cut occurs in both the native and the original component records.
/-- The exact pruning boundary and internal-ratio estimates hold on a
canonical native component in any of the original surface's admissible SL
lifts. At the root the area is transported to the original sample. Off the
root a putative short native simple geodesic projects to the same ambient
curve and gives a short simple geodesic on the original piece. -/
theorem native_pruning_piece_boundary_and_ratio
    (RG : MulticurveRestrictionGeometry G H T) (hg : 1 ≤ g) (hr : 2 ≤ r)
    (root : Fin (T.cut o).components) (side : Fin r → Finset (Fin (T.cut o).components))
    (hside : ∀ e, (T.cut o).IsSide e (side e)) (hroot : ∀ e, root ∉ side e)
    (hgen : ∀ j, j ≠ root → (T.cut o).genus j = 0)
    {K u δ : ℝ} (hu : 0 ≤ u) (hK : 0 ≤ K) (hδ : 2 * Real.pi * u * K < δ)
    (hcover : ∀ γ ∈ pruningWaists X δ, γ ∈ range f) (hshort : ∀ e, H.length (f e) ≤ δ)
    (hQ₁ : X ∉ physicalCommonBoundaryCompetingEvent A g n u)
    (hQ₄ : X ∉ qLongWaistEvent H g n K u)
    (harea : ∀ j, j ≠ root →
      ((R).piece j).model.surface.area univ ≤ ENNReal.ofReal (2 * Real.pi * K))
    (j : Fin (T.cut o).components) :
    ∃ (x : ℍ) (hx : x ∈ cutOpen l.group F),
      sourceImage B hc l F x = pruningPieceInterior R j ∧
      (∀ k, (native x hx).model.curves.length ((native x hx).boundary.curve k) ≤ δ) ∧
      ENNReal.ofReal u ≤ internalCommonBoundaryInfimum (native x hx) := by
  have hcuts (k : Fin r) : ∃ U, (T.cut o).IsSide k U := ⟨side k, hside k⟩
  exact native_pruning_piece_boundary_and_ratio_of_nonroot_length A T AC Cuts ho l hg
    root side hside hroot hu hK hδ hcover hshort hQ₁ hQ₄ harea
    (fun j hj => not_short_simple_in_pruning_nonroot_of_two_edges A T AC Cuts ho RG hg hr
      hcuts hgen j hj hcover) j

end Canonical

set_option maxHeartbeats 4000000 in
-- The native lifts depend on the ordered family chosen on each original sample.
/-- On one original high-probability event, the complete pruning cut and its
branch bounds admit canonical basepoints for every original SL lift. The
short-boundary and internal-ratio estimates hold on those same finite-cut
domains, which are the domains of the variational Neumann form. -/
theorem pruning_canonical_pieces_internal_ratio_high_probability
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / gs i) atTop atTop)
    (C₀ C₁ c : ℝ) (hC₀ : 0 < C₀) (hC₁ : 8 ≤ C₁) (hc : 0 < c)
    (hcδ : 2 * Real.pi * c < 1) :
    let K := fun i => qWaistCutoff (gs i) (ns i) C₁
    let u := fun i => qWaistRatio (gs i) (ns i) C₁ c
    let δ := fun i => qPruningLength (ns i)
    ∃ E : (i : ℕ) → Set (G.Moduli (gs i) (ns i) (fun _ => 0)),
      (∀ i, MeasurableSet (E i)) ∧
      Tendsto (fun i => wpProbability G (gs i) (ns i) (E i)) atTop (nhds 0) ∧
      ∀ᶠ i in atTop, u i ∈ Ioc 0 1 ∧ δ i ∈ Ioc 0 (2 * Real.arsinh 1) ∧
        ∀ X ∉ E i,
          ∃ (r : ℕ) (f : Fin r → H.Primitive (gs i) (ns i) X)
            (o : T.Orbit (gs i) (ns i) r) (ho : T.orbitMem o X f)
            (root : Fin (T.cut o).components) (side : Fin r → Finset (Fin (T.cut o).components)),
            let R := Cuts.cut o X f ho
            (∀ γ, γ ∈ pruningWaists X (δ i) ↔ γ ∈ range f) ∧
            (WP.RandomGeometry.PlanarCut.graph (T.cut o)).IsTree ∧
            (R.piece root).model.genus = gs i ∧
            (∀ v (p : (WP.RandomGeometry.PlanarCut.graph (T.cut o)).Walk root v), p.IsPath →
              (p.length : ℝ) ≤ C₀ * Real.log ((ns i : ℝ) + 2)) ∧
            (∀ e, (T.cut o).IsSide e (side e) ∧ (T.cut o).SideGenus (side e) 0 ∧
              root ∉ side e) ∧
            (∀ e, (∑ j ∈ side e, (R.piece j).model.surface.area univ) ≤
              ENNReal.ofReal (2 * Real.pi * K i)) ∧
            ∀ (l : SL2Lift (sourceDeck (A.model (gs i) (ns i) X).surface)),
              let B := A.model (gs i) (ns i) X
              let hcomplete := AC.complete_domain (gs i) (ns i) X
              letI : DiscreteTopology l.group := source_lift_discrete B.surface l
              letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
              let F₀ := physicalCut A X f
              let F := cutClasses B.surface hcomplete B.curves l F₀
              ∃ (base : Fin (T.cut o).components → ℍ)
                (hbase : ∀ j, base j ∈ cutOpen l.group F),
                (∀ j, sourceImage B hcomplete l F (base j) = pruningPieceInterior R j) ∧
                ∀ j,
                  let Q := WP.V5.Stage1.IntrinsicULift.sourceFiniteCutPiece B hcomplete l F₀
                    (physicalCut_simple A T AC o X f ho) (physicalCut_disjoint A T AC o X f ho)
                    (base j) (hbase j)
                  (∀ k, Q.model.curves.length (Q.boundary.curve k) ≤ δ i) ∧
                    ENNReal.ofReal (u i) ≤ internalCommonBoundaryInfimum Q := by
  classical
  dsimp only
  let K i := qWaistCutoff (gs i) (ns i) C₁
  let u i := qWaistRatio (gs i) (ns i) C₁ c
  let δ i := qPruningLength (ns i)
  obtain ⟨E, hE, hlim, hgeom⟩ :=
    pruning_root_and_branch_bounds_high_probability A T AC Cuts C MI RG
      gs ns hg hd C₀ C₁ c hC₀ hC₁ hc hcδ
  obtain ⟨D, hD, hDlim, hQ⟩ :=
    q_pruning_measurable_exclusion A T AC Cuts MI RG gs ns hg hd C₁ c hC₁ hc hcδ
  obtain ⟨_, _, _, hscale⟩ :=
    pruning_all_pieces_internal_ratio_high_probability A T AC Cuts C MI RG
      gs ns hg hd C₀ C₁ c hC₀ hC₁ hc hcδ
  let Fbad i := qTooFewPantsEvent H (gs i) (ns i)
  have hlimF : Tendsto (fun i => wpProbability G (gs i) (ns i) (Fbad i)) atTop (nhds 0) := by
    apply dense_tendsto_zero_of_genus_indexed
      (fun g n => wpProbability G g n (qTooFewPantsEvent H g n))
      (fun n hn => qTooFewPantsEvent_probability_tendsto_zero H T C MI n hn) gs ns hg hd
  have hlimSum := (hlim.add hDlim).add hlimF
  simp only [add_zero] at hlimSum
  refine ⟨fun i => E i ∪ D i ∪ Fbad i,
    fun i => ((hE i).union (hD i)).union (qTooFewPantsEvent_measurable H _ _), ?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimSum
      (Eventually.of_forall (fun _ => zero_le))
    exact Eventually.of_forall (fun _ =>
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  filter_upwards [hgeom, hQ, hscale, hg.eventually_ge_atTop 1] with i hgi hqi hsi hgenus
  have hKi : 0 < K i := by
    have hu_pos := hqi.1
    change 0 < c * δ i / K i at hu_pos
    exact (div_pos_iff.mp hu_pos).elim And.right (fun hn =>
      ((mul_pos hc hsi.2.1.1).not_gt hn.1).elim)
  refine ⟨hsi.1, hsi.2.1, ?_⟩
  intro X hX
  obtain ⟨r, f, o, ho, root, side, hfamily, htree, hrootGenus, hdepth,
    hsides, hbranch, hpiece, _⟩ := hgi X (fun h => hX (Or.inl (Or.inl h)))
  obtain ⟨hQ₁, hQ₄, _⟩ := hqi.2.2.2 X (fun h => hX (Or.inl (Or.inr h)))
  have hcover γ (hγ : γ ∈ pruningWaists X (δ i)) : γ ∈ range f := (hfamily γ).mp hγ
  have hshort e : H.length (f e) ≤ δ i :=
    (mem_pruningWaists.mp ((hfamily _).mpr (mem_range_self _))).1
  have hr := qPruning_rank_ge_two_of_not_mem_qTooFewPantsEvent H X
    (fun h => hX (Or.inr h)) f hcover
  have hcuts e : ∃ U, (T.cut o).IsSide e U := ⟨side e, (hsides e).1⟩
  have hgen j (hj : j ≠ root) : (T.cut o).genus j = 0 := by
    obtain ⟨e, he, _⟩ := root_branch_partition
      (T.cut o) (T.cut_connected o) root j side
      (fun e => (hsides e).1) (fun e => (hsides e).2.2) hj.symm
    exact planar_side_genus_zero
      (T.cut o) (T.cut_connected o) hcuts e (side e) (hsides e).1 (hsides e).2.1 j he.2
  refine ⟨r, f, o, ho, root, side, hfamily, htree, hrootGenus, hdepth, hsides, hbranch, ?_⟩
  intro l
  have heach j := native_pruning_piece_boundary_and_ratio A T AC Cuts ho l RG hgenus hr
    root side (fun e => (hsides e).1) (fun e => (hsides e).2.2) hgen
    hqi.1.le hKi.le hqi.2.1 hcover hshort hQ₁ hQ₄ hpiece j
  choose base hbase hY hboundary hratio using heach
  exact ⟨base, hbase, hY, fun j => ⟨hboundary j, hratio j⟩⟩

end WP.V5.EndpointCuts
