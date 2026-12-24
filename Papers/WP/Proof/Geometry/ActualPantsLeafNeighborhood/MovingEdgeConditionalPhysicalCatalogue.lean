import Papers.WP.Proof.Critical.ShortConfigurationIntrinsicSimpleLift
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgePreservedPhysicalCore
import Papers.WP.Proof.Geometry.ActualCutCoarsening
import Papers.WP.Proof.Geometry.ActualSupportFilling.Interior

/-! The new cuffs of the actual witness are literal primitive geodesics in
the same original intrinsic marked complement. Their order, lengths, and
disjointness are retained before any conditional WP integration. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w z

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP WP.External WP.RandomGeometry WP.V5.EndpointCuts
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.Critical.PantsCluster
open WP.V5.Stage1.SupportFilling
open scoped Classical

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k m : ℕ} (o : T.Orbit g n k) (q : T.Orbit g n m)
  (X : G.Moduli g n (fun _ => 0)) (τ : Fin m → H.Primitive g n X) (hτ : T.orbitMem q X τ)
  (ι : Fin k ↪ Fin m) (ho : T.orbitMem o X (τ ∘ ι))

local notation "B" => A.model g n X
local notation "D" => T.cut q
local notation "E" => T.cut o
local notation "S" => Cuts.cut q X τ hτ
local notation "Q" => Cuts.cut o X (τ ∘ ι) ho
local notation "Tr" e:max => (B).curves.trace (A.primitiveEquiv g n X (τ e))

/-- The physical parent of a root carrying one original cuff is precisely
the marked complement under the original gluing, including a single old
slot. The physical preserved pant fixes the potentially ambiguous side. -/
private theorem actual_refined_root_parent
    (hg : 1 ≤ g) (R : (D).Gluing ι E)
    (leaf : Fin k → Fin (E).components) (hleaf : ∀ i,PantsLeafData E i (leaf i))
    (i : Fin k) (v : Fin (D).components)
    (hRoot : R.vertexMap v = pantsLeafRoot E leaf i) :
    actualRefinementParent AC Cuts ι hτ ho v = pantsLeafRoot E leaf i := by
  obtain ⟨σ,hσ,hLabels⟩ := actual_refinement_factors_preserving_retained_labels AC Cuts ι hτ ho R
  obtain ⟨w,hFiber,_,_,hPhysical,_⟩ :=
    moving_edge_marked_leaf_preserved_in_actual_augmentation A T AC Cuts o q X (τ ∘ ι)
      ho τ hτ hg ι (fun _ => rfl) R leaf hleaf i
  obtain ⟨x,hx⟩ := (WP.V5.Stage1.OriginalIntersections.cut_piece_intrinsicInterior_nonempty S w).image
    ((S).piece w).point
  have hParent := actualRefinementParent_subset AC Cuts ι hτ ho w hx
  have hLeaf : x ∈ ((Q).piece (leaf i)).point '' intrinsicInterior ((Q).piece (leaf i)).model :=
    hPhysical ▸ hx
  change x ∈ ((Q).piece (actualRefinementParent AC Cuts ι hτ ho w)).point ''
    intrinsicInterior ((Q).piece (actualRefinementParent AC Cuts ι hτ ho w)).model at hParent
  rw [(Q).image_eq] at hParent hLeaf
  have hPos : actualRefinementParent AC Cuts ι hτ ho w = leaf i :=
    hParent.choose_spec.symm.trans hLeaf.choose_spec
  have hFixLeaf : σ (leaf i) = leaf i := calc
    _ = σ (R.vertexMap w) := congrArg σ ((hFiber w).mpr rfl).symm
    _ = actualRefinementParent AC Cuts ι hτ ho w := (hσ w).symm
    _ = _ := hPos
  have hNe := pantsLeafRoot_ne_leaf_self E leaf hleaf i
  have hFixRoot : σ (pantsLeafRoot E leaf i) = pantsLeafRoot E leaf i := by
    rcases pantsLeaf_endpoints E leaf hleaf i with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · rcases hLabels i with ⟨h, _⟩ | ⟨_, h⟩
      · simpa only [h₀] using h
      · rw [h₁,h₀,hFixLeaf] at h
        exact (hNe h.symm).elim
    · rcases hLabels i with ⟨_, h⟩ | ⟨h, _⟩
      · simpa only [h₁] using h
      · rw [h₀,h₁,hFixLeaf] at h
        exact (hNe h.symm).elim
  rw [hσ,hRoot,hFixRoot]

/-- The actual K.11 added edges lift to distinct simple pairwise-disjoint
interior primitive geodesics of the same original marked complement.
Each supplied orbit-slot length is preserved exactly. Removing their
traces gives precisely the original fine components over that root. -/
theorem moving_edge_original_complement_intrinsic_new_curves
    (hg : 1 ≤ g) (R : (D).Gluing ι E)
    (leaf : Fin k → Fin (E).components) (hleaf : ∀ i,PantsLeafData E i (leaf i))
    (i : Fin k) :
    let C := (Q).piece (pantsLeafRoot E leaf i)
    let New := {e : Fin m // e ∉ range ι}
    ∃ γ : New → C.model.curves.Primitive,
      Function.Injective γ ∧
      (∀ e, C.primitiveProjection (γ e) = A.primitiveEquiv g n X (τ e.val) ∧
        C.model.curves.length (γ e) = H.length (τ e.val) ∧
        SimpleTrace C.model (γ e) ∧ C.model.curves.trace (γ e) ⊆ intrinsicInterior C.model) ∧
      Pairwise (fun e f => Disjoint (C.model.curves.trace (γ e)) (C.model.curves.trace (γ f))) ∧
      C.point '' (intrinsicInterior C.model \ ⋃ e : New, C.model.curves.trace (γ e)) =
        ⋃ a : {a : Fin (D).components // R.vertexMap a = pantsLeafRoot E leaf i},
          pruningPieceInterior S a.val := by
  let c := pantsLeafRoot E leaf i
  let C := (Q).piece c
  let New := {e : Fin m // e ∉ range ι}
  obtain ⟨v,hRoot⟩ := R.vertex_surjective c
  have hParent := actual_refined_root_parent A T AC Cuts o q X τ hτ ι ho hg R leaf hleaf i v hRoot
  have hCuffParent (e : New) : R.vertexMap ((D).edgeVertex (e.val,0)) = c := by
    let a := R.vertexMap ((D).edgeVertex (e.val,0))
    let Evert := pantsCutVertexEquiv E leaf hleaf (T.cut_connected o) i
    obtain ⟨x,hx⟩ := Evert.surjective a
    cases x with
    | none => exact hx.symm
    | some j =>
      have he : R.vertexMap ((D).edgeVertex (e.val,0)) = leaf j := hx.symm
      obtain ⟨w,hw,hPants,_⟩ :=
        WP.V5.Critical.DisjointPants.moving_witness_pants_leaf_unchanged R (T.cut_stable q) j (leaf j) (hleaf j)
      have hEq : e.val = ι j :=
        (pantsLeaf_edge_iff D (ι j) w hPants e.val).mp (Or.inl ((hw _).mp he))
      exact (e.property ⟨j,hEq.symm⟩).elim
  have hAvoid (a b : Fin m) (hne : a ≠ b) : Disjoint (Tr a) (Tr b) :=
    (AC.disjoint_iff g n X _ _ ((T.orbit_injective q X τ hτ).ne hne)).mp
      (T.orbit_disjoint q X τ hτ a b hne)
  have hInclusion (e : New) : Tr e.val ⊆ C.point '' intrinsicInterior C.model := by
    intro x hx
    let a := (D).edgeVertex (e.val,0)
    have hC := actualRefinementParent_subset AC Cuts ι hτ ho a
    rw [actual_refined_root_parent A T AC Cuts o q X τ hτ ι ho hg R leaf hleaf i a (hCuffParent e)] at hC
    have hFront : x ∈ frontier (pruningPieceInterior S a) :=
      (mem_pruningPiece_frontier (ho := hτ) AC Cuts).mpr ⟨e.val,0,rfl,hx⟩
    have hClosed := closure_mono hC (frontier_subset_closure hFront)
    rw [closure_eq_self_union_frontier] at hClosed
    refine hClosed.resolve_right ?_
    intro hB
    obtain ⟨a,_,_,ha⟩ := (mem_pruningPiece_frontier (ho := ho) AC Cuts).mp hB
    exact Set.disjoint_left.mp (hAvoid e.val (ι a) (fun he => e.property ⟨a,he.symm⟩)) hx ha
  choose γ hProjection hInterior using fun e : New =>
    exists_native_primitive_interior C (Cuts.region o X (τ ∘ ι) ho c)
      (A.primitiveEquiv g n X (τ e.val)) (hInclusion e)
  have hInj : Function.Injective γ := by
    intro e f h
    apply Subtype.ext
    exact (T.orbit_injective q X τ hτ) ((A.primitiveEquiv g n X).injective
      ((hProjection e).symm.trans ((congrArg C.primitiveProjection h).trans (hProjection f))))
  have hTrace (e : New) : C.point '' C.model.curves.trace (γ e) = Tr e.val := by
    rw [←hProjection e,←intrinsicPiece_trace_projection C]
  refine ⟨γ,hInj,fun e => ⟨hProjection e,?_,?_,hInterior e⟩,?_,?_⟩
  · rw [←C.length_preserved,hProjection,A.length_eq]
  · apply WP.Critical.ShortConfiguration.intrinsicPiece_simple_of_projection_simple C
    rw [hProjection]
    exact (AC.simple_iff g n X _).mp (T.orbit_simple q X τ hτ e.val)
  · intro e f hef
    apply Set.disjoint_left.mpr
    intro p hp hp'
    exact Set.disjoint_left.mp (hAvoid e.val f.val (fun he => hef (Subtype.ext he)))
      ((hTrace e).subset ⟨p,hp,rfl⟩) ((hTrace f).subset ⟨p,hp',rfl⟩)
  · have hFiber (a : Fin (D).components) :
        actualRefinementParent AC Cuts ι hτ ho a = c ↔ R.vertexMap a = c := by
      simpa only [hParent,hRoot,show c = pantsLeafRoot E leaf i from rfl] using
        actual_refinement_parent_eq_iff_gluing AC Cuts ι hτ ho R a v
    ext x
    constructor
    · rintro ⟨p,⟨hp,hNone⟩,rfl⟩
      have hOpen : C.point p ∈ pruningPieceInterior Q c := ⟨p,hp,rfl⟩
      have hCoarse := hOpen
      rw [pruningPieceInterior,(Q).image_eq] at hCoarse
      have hFine : C.point p ∈ cutComplement A τ := by
        intro e he
        by_cases hOld : e ∈ range ι
        · obtain ⟨j,rfl⟩ := hOld
          exact hCoarse.choose j he
        · let e' : New := ⟨e,hOld⟩
          obtain ⟨y,hy,heq⟩ := (hTrace e').symm.subset he
          have hEq : y = p := C.interior_injective (hInterior e' hy) hp heq
          exact hNone (mem_iUnion.mpr ⟨e',hEq ▸ hy⟩)
      let a := (S).componentEquiv (ConnectedComponents.mk ⟨C.point p,hFine⟩)
      have ha : C.point p ∈ pruningPieceInterior S a := by
        rw [pruningPieceInterior,(S).image_eq]
        exact ⟨hFine,rfl⟩
      have hRead := actualRefinementParent_subset AC Cuts ι hτ ho a ha
      rw [pruningPieceInterior,(Q).image_eq] at hRead
      have hParentA := hRead.choose_spec.symm.trans hCoarse.choose_spec
      exact mem_iUnion.mpr ⟨⟨a,(hFiber a).mp hParentA⟩,ha⟩
    · intro hx
      obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      have hRead := actualRefinementParent_subset AC Cuts ι hτ ho a.val ha
      rw [(hFiber a.val).mpr a.property] at hRead
      obtain ⟨p,hp,rfl⟩ : x ∈ C.point '' intrinsicInterior C.model := hRead
      refine ⟨p,⟨hp,?_⟩,rfl⟩
      intro hBad
      obtain ⟨e,he⟩ := mem_iUnion.mp hBad
      rw [pruningPieceInterior,(S).image_eq] at ha
      exact ha.choose e.val ((hTrace e).subset ⟨p,he,rfl⟩)

end WP.V5.Stage1.LeafNeighborhood
