import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeJointFailureCut
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeActualComplexity
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeSpineNoncyclic
import Papers.WP.Proof.Critical.ShortConfigurationNetworkNonloop

/-! The original exterior arc witness has the exact low-complexity
refined component required by (K.11) and (K.12). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w uT

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry
open WP.Critical.ShortConfiguration WP.V5.Stage1.SourceLoops
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.LeafGenerators
open WP.V5.Stage1.FirstExteriorArc WP.V5.Stage1.ExteriorArc
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.GlobalFactory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators

open WP.V5.Stage1.CarrierMonodromy

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,uT} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _=>0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance exactArcComplexityDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance exactArcComplexityFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "Q" => CutComponentRealization.piece (Cuts.cut o X κ hκ)


theorem moving_edge_actual_exterior_arc_root_witness_with_complexity
    (RG : MulticurveRestrictionGeometry G H T) (hg : 1 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (hz : ∀ i,z i∈cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (z i) =
      (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model)
    (i j : Fin k) (a : ℝ → ℍ) (ℓ : ℝ) (hℓ : 0 < ℓ) (ha : Isometry a)
    (h₀ : (B).surface.project (a 0) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ i)))
    (h₁ : (B).surface.project (a ℓ) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ j)))
    (hInj : InjOn ((B).surface.project ∘ a) (Icc 0 ℓ))
    (hAvoid : ∀ t ∈ Ioo 0 ℓ, ∀ e, (B).surface.project (a t) ∉ range (Q (leaf e)).point) :
    ∃ (m : ℕ) (p : T.Orbit g n (k+m)) (ι : Fin k ↪ Fin (k+m))
      (τ : Fin (k+m) → H.Primitive g n X) (hτ : T.orbitMem p X τ)
      (U : (T.cut p).Gluing ι (T.cut o)) (v : Fin (T.cut p).components) (b₀ b₁ : Fin 2),
      m ≤ (if i=j then 2 else 1) ∧ (∀ e, τ (ι e) = κ e) ∧
      (∑ e ∈ Finset.univ.filter (· ∉ range ι),H.length (τ e)) ≤
        (if i=j then H.length (κ i) else H.length (κ i)+H.length (κ j))+2*ℓ ∧
      ((B).surface.project ∘ a) '' Ioo 0 ℓ ⊆
        ((Cuts.cut p X τ hτ).piece v).point '' intrinsicInterior ((Cuts.cut p X τ hτ).piece v).model ∧
      (T.cut p).edgeVertex (ι i,b₀) = v ∧ (T.cut p).edgeVertex (ι j,b₁) = v ∧
      (i ≠ j → (ι i,b₀) ≠ (ι j,b₁)) ∧ U.vertexMap v = pantsLeafRoot (T.cut o) leaf i ∧
      (∀ e ∉ range ι, ∃ b : Fin 2, (T.cut p).edgeVertex (e,b) = v) ∧
      WP.complexity ((T.cut p).genus v) ((T.cut p).boundaryCount v) ≤ 1 := by
  obtain ⟨m,p,ι,τ,hτ,U,v,b₀,b₁,hCount,hRead,hLen,hArc,hb₀,hb₁,hNe,hRoot,hNew,N,D,hN,hC,hV,hE,hJ⟩ :=
    moving_edge_actual_exterior_arc_root_witness_with_cells A T AC Cuts o X κ hκ l RG hg
      leaf hleaf z hz hY i j a ℓ hℓ ha h₀ h₁ hInj hAvoid
  let γ := A.primitiveEquiv g n X (κ i)
  let δ := A.primitiveEquiv g n X (κ j)
  let E := sourceIsometry (B).surface hc l
  let P₀ := primitiveEquiv (B).surface hc (B).curves l
  have hi (t : ℝ) : E (OrbitSurface.projection l.group (a t)) = (B).surface.project (a t) :=
    sourceIsometry_projection (B).surface hc l (a t)
  have haCont : Continuous ((B).surface.project ∘ a) := by
    have he : (B).surface.project ∘ a = E ∘ OrbitSurface.projection l.group ∘ a := funext fun t => (hi t).symm
    rw [he]
    exact E.continuous.comp ((OrbitSurface.continuous_projection l.group).comp ha.continuous)
  have hTr (f : (B).curves.Primitive) : IsPathConnected ((B).curves.trace f) := by
    rw [← primitiveEquiv_trace (B).surface hc (B).curves l f]
    change IsPathConnected (E '' (OrbitSurface.projection l.group ''
      range (Classes.representative l.group (P₀ f)).axis))
    exact ((isPathConnected_range (Classes.representative l.group (P₀ f)).isometry.continuous).image
      (OrbitSurface.continuous_projection l.group)).image E.continuous
  have hn : IsPathConnected N.support := by
    rw [hN,Set.union_right_comm]
    have hAc := ((convex_Icc (0:ℝ) ℓ).isPathConnected ⟨0,le_rfl,hℓ.le⟩).image haCont
    apply ((hTr γ).union hAc ⟨_,h₀,⟨0,⟨le_rfl,hℓ.le⟩,rfl⟩⟩).union (hTr δ)
    exact ⟨_,Or.inr ⟨ℓ,⟨hℓ.le,le_rfl⟩,rfl⟩,h₁⟩
  let : PreconnectedSpace N.support := isPreconnected_iff_preconnectedSpace.mp hn.isConnected.isPreconnected
  obtain ⟨e,he⟩ := network_has_nonloop_edge_of_two_vertices N hV
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hℓ
  have hzN : (B).surface.project (a t) ∈ N.support := by
    rw [hN]
    exact Or.inr ⟨t,Ioo_subset_Icc_self ht,rfl⟩
  have hγ : InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (P₀ γ)).axis)
      (Ico 0 (Classes.length l.group (P₀ γ))) :=
    (WP.V5.Stage1.PrimitiveTransport.primitiveEquiv_simple_iff (B).surface hc (B).curves l γ).mp
      ((AC.simple_iff g n X (κ i)).mp (T.orbit_simple o X κ hκ i))
  have hAvoid' (s : ℝ) (hs : s ∈ Ioo 0 ℓ) : (B).surface.project (a s) ∉ (B).curves.trace γ := by
    intro h
    have h' : (B).surface.project (a s) ∈ frontier ((Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model) := by
      rw [← intrinsic_boundary_image_eq_frontier _ (Cuts.region o X κ hκ (leaf i)),
        actual_leaf_boundary_image_eq_waist A T AC Cuts o X κ hκ leaf hleaf i]
      exact h
    have hm := frontier_subset_closure h'
    rw [← intrinsic_point_range_eq_closure_interior _ (Cuts.region o X κ hκ (leaf i))] at hm
    exact hAvoid s hs i hm
  have hNon := moving_edge_spine_not_isCyclic B hc l N γ δ hγ a ha ℓ hℓ h₀ h₁ hAvoid' hN t
    (Ioo_subset_Icc_self ht) hzN
  let Ff := cutClasses (B).surface hc (B).curves l (physicalCut A X τ)
  let Qf := (Cuts.cut p X τ hτ).piece v
  let Ω := Qf.point '' intrinsicInterior Qf.model
  have htΩ : (B).surface.project (a t) ∈ Ω := hArc ⟨t,ht,rfl⟩
  have htF : a t ∈ cutOpen l.group Ff :=
    (physicalCutOpen_iff A T AC X τ l (a t)).mpr (by
      change (B).surface.project (a t) ∈ Qf.point '' intrinsicInterior Qf.model at htΩ
      rw [(Cuts.cut p X τ hτ).image_eq] at htΩ
      exact htΩ.choose)
  obtain ⟨y,hy,hYf⟩ := exists_original_component_native_image A T AC p X τ hτ l
    (Cuts.cut p X τ hτ) v
  have hAt : sourceImage B hc l Ff (a t) = Ω := by
    have hyΩ : sourceImage B hc l Ff y = Ω := hYf
    rw [←hyΩ]
    have hHit : OrbitSurface.projection l.group (a t) ∈ ambientComponentImage l.group Ff y := by
      rw [←hyΩ] at htΩ
      obtain ⟨q,hq,hEq⟩ := htΩ
      exact (E.injective (hEq.trans (hi t).symm)) ▸ hq
    have he' : ambientComponentImage l.group Ff (a t) = ambientComponentImage l.group Ff y :=
      ambient_images_eq_of_meet l.group Ff (a t) y htF
        ⟨_,⟨_,mem_cutComponent l.group Ff (a t) htF,rfl⟩,hHit⟩
    unfold sourceImage
    rw [he']
  have hSupp : N.support ⊆ sourceImage B hc l Ff (a t) ∪
      ⋃ c : Fin k, (B).curves.trace (A.primitiveEquiv g n X (κ c)) := by
    rw [hAt,hN]
    rintro _ ((h | h) | ⟨s,hs,rfl⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨i,h⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨j,h⟩)
    by_cases hS : s = 0
    · subst s
      exact Or.inr (mem_iUnion.mpr ⟨i,h₀⟩)
    by_cases hS' : s = ℓ
    · subst s
      exact Or.inr (mem_iUnion.mpr ⟨j,h₁⟩)
    exact Or.inl (hArc ⟨s,⟨lt_of_le_of_ne hs.1 (Ne.symm hS),lt_of_le_of_ne hs.2 hS'⟩,rfl⟩)
  have hBound := moving_edge_actual_refined_root_complexity_add_two_le_edges_of_nonloop
    A T AC Cuts o p X κ hκ τ hτ l hg ι hRead U leaf hleaf N D hC (a t) hzN htF
    hNon hSupp hJ v hAt e he
  refine ⟨m,p,ι,τ,hτ,U,v,b₀,b₁,hCount,hRead,hLen,hArc,hb₀,hb₁,hNe,hRoot,hNew,?_⟩
  omega

/-- The first native failure has the original short augmented witness and
the precise complexity bound on its same marked root. -/
theorem moving_edge_joint_failure_actual_root_witness_with_complexity
    (RG : MulticurveRestrictionGeometry G H T) (hg : 1 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (hz : ∀ i,z i∈cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (z i) =
      (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model)
    (R : ℝ)
    (hFail : ¬Function.Injective (jointNeighborhoodProjection l.group (fun _ : Fin k => F) z (fun _=>R))) :
    ∃ (i j : Fin k) (ℓ : ℝ) (m : ℕ), 0 < ℓ ∧ ℓ < 2*R ∧ m ≤ (if i=j then 2 else 1) ∧
      ∃ (p : T.Orbit g n (k+m)) (ι : Fin k ↪ Fin (k+m))
        (τ : Fin (k+m) → H.Primitive g n X) (U : (T.cut p).Gluing ι (T.cut o))
        (v : Fin (T.cut p).components) (b₀ b₁ : Fin 2),
        T.orbitMem p X τ ∧ (∀ e, τ (ι e) = κ e) ∧
        (∑ e ∈ Finset.univ.filter (· ∉ range ι),H.length (τ e)) ≤
          (if i=j then H.length (κ i) else H.length (κ i)+H.length (κ j))+2*ℓ ∧
        (T.cut p).edgeVertex (ι i,b₀) = v ∧ (T.cut p).edgeVertex (ι j,b₁) = v ∧
        (i ≠ j → (ι i,b₀) ≠ (ι j,b₁)) ∧ U.vertexMap v = pantsLeafRoot (T.cut o) leaf i ∧
        (∀ e ∉ range ι, ∃ b : Fin 2, (T.cut p).edgeVertex (e,b) = v) ∧
        WP.complexity ((T.cut p).genus v) ((T.cut p).boundaryCount v) ≤ 1 := by
  obtain ⟨_,_,_,i,j,_,_,a,ℓ,_,_,_,hPos,hShort,ha,_,_,hTraceC,hTraceD,hInj,_,hAvoid,_⟩ :=
    moving_edge_first_exterior_arc_of_failure A T AC Cuts o X κ hκ l leaf hleaf z hz hY R hFail
  obtain ⟨m,p,ι,τ,hτ,U,v,b₀,b₁,hm,hRead,hLen,_,hSide₀,hSide₁,hNe,hRoot,hNew,hComplexity⟩ :=
    moving_edge_actual_exterior_arc_root_witness_with_complexity A T AC Cuts o X κ hκ l RG hg leaf hleaf z hz hY
      i j a ℓ hPos ha hTraceC hTraceD hInj hAvoid
  exact ⟨i,j,ℓ,m,hPos,hShort,hm,p,ι,τ,U,v,b₀,b₁,hτ,hRead,hLen,hSide₀,hSide₁,hNe,hRoot,hNew,hComplexity⟩

end WP.V5.Stage1.LeafNeighborhood
