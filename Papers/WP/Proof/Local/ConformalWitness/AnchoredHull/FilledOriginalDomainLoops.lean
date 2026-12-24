import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalSmoothHullCap
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.FilledFundamentalGroup
import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.FilledCutInclusion

/-! Whole loops in a smooth precompact original domain move into the one
actual finite cap containing its hull. Only the intrinsic cap's
simple connectivity is needed to kill their based classes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open Set MeasureTheory CategoryTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FiniteCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1 WP.V5.Stage1.CorePI1
open WP.V5.Stage1.CompactCoreBoundary WP.V5.Stage1.CyclicMetric
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FiniteCuspCap

private theorem pi1_map_eq_one_of_homotopy {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f g : C(X,Y)} (H : f.Homotopy g)
    (x : X) (q : FundamentalGroup X x) (h : FundamentalGroup.map g x q = 1) :
    FundamentalGroup.map f x q = 1 := by
  let n := FundamentalGroupoidFunctor.homotopicMapsNatIso H
  have hn := n.naturality (FundamentalGroup.toArrow q)
  change FundamentalGroup.toArrow (FundamentalGroup.map f x q) ≫ n.app (FundamentalGroupoid.mk x) =
    n.app (FundamentalGroupoid.mk x) ≫ FundamentalGroup.toArrow (FundamentalGroup.map g x q) at hn
  rw [h] at hn
  apply (cancel_mono (n.app (FundamentalGroupoid.mk x))).mp
  exact hn.trans (by
    let s := FundamentalGroupoid.mk x
    exact (Category.comp_id (n.app s)).trans (Category.id_comp (n.app s)).symm)

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
  (Ω : Set (OrbitSurface l.group)) [PathConnectedSpace Ω] (x : ℍ)

local instance filledOriginalDeckDiscrete : DiscreteTopology l.group :=
  CoherentLift.lift_discrete Γ l
local instance filledOriginalDeckFree : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l

local notation "H" => componentGroup l.group Ω x
local notation "HK" => componentGroup_le l.group Ω x
local instance filledOriginalMonodromyDiscrete : DiscreteTopology H :=
  SubgroupLoops.discrete_of_le H l.group HK
local instance filledOriginalMonodromyFree : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H l.group HK

local notation "G" => originalDomainPSLGroup Γ l Ω x
local notation "C₀" => CoreCover.coreDomain G
local notation "Q" => OrbitSurface H
local notation "π" => OrbitSurface.projection l.group
local notation "I" => SubgroupLoops.inclusion H l.group HK
local notation "U" => OrbitSurface.projection H '' connectedComponentIn (π ⁻¹' Ω) x
local notation "Y" => I '' imageDomain H C₀
local notation "A" => OrbitSurface.area l.group

/-- In the original cusp filling every class carried by a precompact
smooth domain dies once its actual finite cap has simply connected cusp
completion. The homotopy moves the entire original lifted domain at once. -/
theorem actual_filled_domain_map_eq_one_of_finite_cap_topology
    (hΩ : IsOpen Ω) (hx : π x ∈ Ω) (hCompact : IsCompact (closure Ω))
    (hSmooth : HasNativeSmoothBoundary l.group Ω) (hNon : ¬ IsCyclic G)
    (hInfinite : A univ = ⊤)
    (hFiniteSide : ∀ c : Classes.Primitive l.group,
      InjOn (π ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) →
      ∃ z ∉ Classes.trace l.group c, A (connectedComponentIn (Classes.trace l.group c)ᶜ z) ≠ ⊤)
    (hCap : ∀ (c : Classes.Primitive l.group) (z : ℍ), π z ∉ Classes.trace l.group c →
      InjOn (π ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) →
      A (connectedComponentIn (Classes.trace l.group c)ᶜ (π z)) ≠ ⊤ →
      let J := pieceGroup l.group {c} z
      let C := pieceDomain l.group {c} z
      SimplyConnectedSpace (oldPoint J '' imageDomain J C ∪ AddedCenters J : Set (FilledPoint J)))
    (p : closure Ω) (u : FundamentalGroup (closure Ω) p) :
    FundamentalGroup.map
      ((oldInclusion l.group).comp ⟨Subtype.val,continuous_subtype_val⟩) p u = 1 := by
  let hNear := actual_smooth_domain_preconnected_boundary_slices l.group Ω hSmooth
  have hFG := originalDomainPSLGroup_fg Γ l Ω x hΩ hx hCompact hNear
  let l₀ := originalDomainCoherentLift Γ l Ω x
  let : DiscreteTopology G := DiscreteTopology.of_subset
    (inferInstance : DiscreteTopology Γ) (originalDomainPSLGroup_le Γ l Ω x)
  let : IsCancelSMul G ℍ := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    intro a z ha
    let e := Subgroup.inclusion (originalDomainPSLGroup_le Γ l Ω x)
    apply Subgroup.inclusion_injective (originalDomainPSLGroup_le Γ l Ω x)
    rw [map_one]
    exact IsCancelSMul.eq_one_of_smul (g := e a) (x := z) ha
  obtain ⟨⟨o,ho⟩,hGeo,_,hFr⟩ :=
    StrongFGCore.Classical.finitelyGenerated_core_geometry G l₀ hFG hNon
  have hInv : Invariant H C₀ := FGCore.core_invariant G l₀
  have hc := CoreCover.coreDomain_closed G
  have hB := boundary_compact_of_projected_frontier H C₀ hInv hc hFr
  obtain ⟨e,⟨hPush⟩⟩ := exists_actual_core_funnel_compression H C₀ hInv hc
    (CoreCover.coreDomain_convex G) hGeo hB o ho
  have hEmpty : HasNativeSmoothBoundary l.group (∅ : Set (OrbitSurface l.group)) := by
    intro z hz
    rw [frontier_empty] at hz
    exact hz.elim
  have hCross : NativeBoundariesTransverse l.group Ω ∅ := by
    intro z _ hz
    rw [frontier_empty] at hz
    exact hz.elim
  obtain ⟨_,c,hSimple,q,_,hq,hAFin,hContain,_,_,_⟩ :=
    actual_original_transverse_union_hull_cap_bounds_of_finite_sides Γ l Ω x Ω ∅
      (union_empty Ω).symm hInfinite hΩ isOpen_empty hx hCompact (by simp) hSmooth hEmpty hCross
      hNon (fun c _ _ hs => hFiniteSide c hs)
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective l.group q
  let V := connectedComponentIn (Classes.trace l.group c)ᶜ (π z)
  have hVFin : A V ≠ ⊤ := ne_top_of_le_ne_top hAFin (measure_mono subset_closure)
  let J := pieceGroup l.group {c} z
  let C := pieceDomain l.group {c} z
  let hCut := singleton_waist_cutOpen l.group c z hq
  let K := (oldPoint l.group '' closure V ∪
    range (newPoint l.group ∘ finiteCutCuspClassMap l.group {c} z hCut) : Set (FilledPoint l.group))
  obtain ⟨eCap⟩ := actual_finite_waist_filled_side_homeomorph l.group c z hq hSimple hInfinite hVFin
  let : SimplyConnectedSpace
      (oldPoint J '' imageDomain J C ∪ AddedCenters J : Set (FilledPoint J)) :=
    hCap c z hq hSimple hVFin
  let : SimplyConnectedSpace K := eCap.symm.toHomotopyEquiv.simplyConnectedSpace
  let E := actual_original_domain_closure_homeomorph l.group Ω x hΩ hx hCompact hNear
  let j : C(closure Ω,Q) := ⟨fun v => (E.symm v).val,continuous_subtype_val.comp E.symm.continuous⟩
  let move : C(Q,Q) := ⟨fun v => (e v).val,continuous_subtype_val.comp e.continuous⟩
  let into : C(Q,FilledPoint l.group) := (oldInclusion l.group).comp I
  let F : C(closure Ω,FilledPoint l.group) := into.comp j
  let M : C(closure Ω,FilledPoint l.group) := into.comp (move.comp j)
  have hF : F = (oldInclusion l.group).comp ⟨Subtype.val,continuous_subtype_val⟩ := by
    ext v
    exact congrArg (fun q : closure Ω => oldPoint l.group q.val) (E.apply_symm_apply v)
  have hM (v : closure Ω) : M v ∈ K := by
    apply Or.inl
    refine mem_image_of_mem _ (hContain ?_)
    exact mem_image_of_mem I (interior_subset (e (j v)).property)
  let Cmap : C(closure Ω,K) := ⟨fun v => ⟨M v,hM v⟩,M.continuous.subtype_mk hM⟩
  have hMap : FundamentalGroup.map M p u = 1 := by
    have heq : M = (⟨Subtype.val,continuous_subtype_val⟩ : C(K,FilledPoint l.group)).comp Cmap := rfl
    rw [heq,pi1_map_comp]
    change FundamentalGroup.map (⟨Subtype.val,continuous_subtype_val⟩ : C(K,FilledPoint l.group))
      (Cmap p) (FundamentalGroup.map Cmap p u) = 1
    rw [show FundamentalGroup.map Cmap p u = 1 from Subsingleton.elim _ _,map_one]
  have hHom : F.Homotopy M := (ContinuousMap.Homotopy.refl into).comp (hPush.compContinuousMap j)
  rw [← hF]
  exact pi1_map_eq_one_of_homotopy hHom p u hMap

end WP.V5.Local.ConformalWitness.AnchoredHull
