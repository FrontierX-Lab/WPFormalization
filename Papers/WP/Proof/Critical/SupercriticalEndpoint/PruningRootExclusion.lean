import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFillAmbient
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRegions

/-! Actual closed pruning branches fill an internal two-sided partition
of the genus-bearing root in Appendix Q.2. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open Set WP.External WP.V5.CommonBoundary WP.V5.EndpointWaists
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open scoped BigOperators

universe u v w z

/-- After the ambient root sides and their area bounds have been identified,
the actual maximal branches supply the fill-back and exclusion argument. -/
theorem no_internal_root_partition_of_pruning_exclusions
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {g n r m : ℕ} {X : G.Moduli g n (fun _ => 0)} (hg : 1 ≤ g) (hm : 0 < m)
    {pruning : Fin r → H.Primitive g n X} {o : T.Orbit g n r} (ho : T.orbitMem o X pruning)
    (root : Fin (T.cut o).components) (side : Fin r → Finset (Fin (T.cut o).components))
    (hside : ∀ e, (T.cut o).IsSide e (side e)) (hroot : ∀ e, root ∉ side e)
    (f : Fin m → H.Primitive g n X) {K u δ : ℝ} (hu : 0 ≤ u) (hδ : 2 * Real.pi * u * K < δ)
    (hcover : ∀ γ, γ ∈ pruningWaists X δ → γ ∈ range pruning)
    (hi : Function.Injective f) (hs : ∀ e, SimpleTrace (A.model g n X) (A.primitiveEquiv g n X (f e)))
    (hd : ∀ e j, e ≠ j → Disjoint (pruningTrace A f e) (pruningTrace A f j))
    (hint : ∀ e, pruningTrace A f e ⊆ pruningPieceInterior (Cuts.cut o X pruning ho) root)
    {left right : Set (A.model g n X).surface.Point}
    (hsplit : left ∪ right =
      closure (pruningPieceInterior (Cuts.cut o X pruning ho) root) ∩ cutComplement A f)
    (hl : IsConnected left) (hr : IsConnected right)
    (hlc : IsClosed ((Subtype.val : cutComplement A f → _) ⁻¹' left))
    (hrc : IsClosed ((Subtype.val : cutComplement A f → _) ⁻¹' right))
    (hdis : Disjoint left right)
    (hfront : ∀ e, pruningTrace A f e ⊆ closure left ∧ pruningTrace A f e ⊆ closure right)
    (hlenL : (∑ e, H.length (f e)) ≤ u * ((A.model g n X).surface.area left).toReal)
    (hlenR : (∑ e, H.length (f e)) ≤ u * ((A.model g n X).surface.area right).toReal)
    (hQ₁ : X ∉ physicalCommonBoundaryCompetingEvent A g n u)
    (hQ₄ : X ∉ qLongWaistEvent H g n K u) : False := by
  let R := Cuts.cut o X pruning ho
  let I := pruningPieceInterior R root
  let cap := fun e : PruningRootEdge (T.cut o) root => pruningBlock R (side e)
  have hIR : I ⊆ cutComplement A pruning := by
    change (R.piece root).point '' intrinsicInterior (R.piece root).model ⊆ cutComplement A pruning
    rw [R.image_eq]
    exact fun _ hx => hx.choose
  have hattach (e : PruningRootEdge (T.cut o) root) :
      cap e ∩ closure I = pruningTrace A pruning e :=
    pruningBlock_attachment (ho := ho) AC Cuts root e (hside e) (hroot e) e.property
  have havoid (e : PruningRootEdge (T.cut o) root) : cap e ⊆ cutComplement A f :=
    pruningBlock_subset_internal_cutComplement (ho := ho) AC Cuts root e
      (hside e) (hroot e) e.property f hint
  have hattachConn (e : PruningRootEdge (T.cut o) root) : IsConnected (cap e ∩ closure I) := by
    rw [hattach]
    exact ⟨WP.Critical.ShortConfiguration.primitive_trace_nonempty _ _,
      WP.Critical.ShortConfiguration.primitive_trace_preconnected _ _⟩
  obtain ⟨hphysical, harea⟩ := physical_common_boundary_fill_ambient A f (cap := cap) hsplit hl hr hlc hrc hdis
    (fun e => isConnected_pruningBlock (ho := ho) AC Cuts e (hside e))
    (fun e => isClosed_pruningBlock R (side e))
    (pruning_root_caps_disjoint (ho := ho) AC Cuts root side hside hroot) havoid hattachConn
    (pruning_root_caps_cover (ho := ho) AC Cuts root side hside hroot) hfront hu hlenL hlenR
  exact no_internal_common_boundary_of_pruning_exclusions A T AC Cuts hg hm pruning f hu hδ
    hcover hi hs hd (fun e => (hint e).trans hIR) hphysical harea hQ₁ hQ₄

end WP.V5.EndpointCuts
