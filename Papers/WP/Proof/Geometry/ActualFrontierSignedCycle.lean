import Papers.WP.Proof.Geometry.ActualFrontierEdgeReparametrization
import Papers.WP.Proof.Geometry.CompactConvexOrderedPolygon

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits Set Metric unitInterval _root_.Topology
open scoped UpperHalfPlane MatrixGroups Pointwise Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f)) (c : ℂ) (hc : c ∈ interior (affineRegion f))

/-- Native endpoint choice and cyclic endpoint choice differ by an actual permutation. -/
lemma cyclicFace_native_endpoints (i : Fin (affineVertices f).card) :
    (faceStart f hcompact (cyclicTrueFace f hcompact c hc i) = orderedAffineVertex f c hc i ∧
      faceFinish f hcompact (cyclicTrueFace f hcompact c hc i) =
        orderedAffineVertex f c hc (finRotate (affineVertices f).card i)) ∨
    (faceStart f hcompact (cyclicTrueFace f hcompact c hc i) =
        orderedAffineVertex f c hc (finRotate (affineVertices f).card i) ∧
      faceFinish f hcompact (cyclicTrueFace f hcompact c hc i) = orderedAffineVertex f c hc i) := by
  let e := cyclicTrueFace f hcompact c hc i
  have he := face_endpoints_spec f hcompact e
  have hu := orderedAffineVertex_extreme f c hc i
  have hv := orderedAffineVertex_extreme f c hc (finRotate (affineVertices f).card i)
  have hs : segment ℝ (faceStart f hcompact e) (faceFinish f hcompact e) =
      segment ℝ (orderedAffineVertex f c hc i)
        (orderedAffineVertex f c hc (finRotate (affineVertices f).card i)) :=
    he.2.2.2.symm.trans (cyclicTrueFace_spec f hcompact c hc i)
  have ha : faceStart f hcompact e ∈ segment ℝ (orderedAffineVertex f c hc i)
      (orderedAffineVertex f c hc (finRotate (affineVertices f).card i)) := by
    rw [← hs]
    exact left_mem_segment ℝ _ _
  have hb : faceFinish f hcompact e ∈ segment ℝ (orderedAffineVertex f c hc i)
      (orderedAffineVertex f c hc (finRotate (affineVertices f).card i)) := by
    rw [← hs]
    exact right_mem_segment ℝ _ _
  rcases (mem_extremePoints_iff_forall_segment.mp he.2.1).2 _ hu.1 _ hv.1 ha with ha | ha
  · rcases (mem_extremePoints_iff_forall_segment.mp he.2.2.1).2 _ hu.1 _ hv.1 hb with hb | hb
    · exact (he.1 (ha.symm.trans hb)).elim
    · exact Or.inl ⟨ha.symm, hb.symm⟩
  · rcases (mem_extremePoints_iff_forall_segment.mp he.2.2.1).2 _ hu.1 _ hv.1 hb with hb | hb
    · exact Or.inr ⟨ha.symm, hb.symm⟩
    · exact (he.1 (ha.symm.trans hb)).elim

end WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.Topology.RationalNativeGraph

variable {X V J : Type} [TopologicalSpace X] (d : Data X V J)
variable [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace J] [DiscreteTopology J]
variable [Finite V] [Finite J] [T2Space X]
variable {n : ℕ} (e : Fin n ≃ J) (v : Fin n → V) (r : Fin n → Bool)

def cycleStartDart (i : Fin n) : J × Fin 2 := (e i, if r i then 1 else 0)
def cycleFinishDart (i : Fin n) : J × Fin 2 := (e i, if r i then 0 else 1)

/-- The sum is an actual vector in the old MV dart coordinate module. -/
def cycleMorphism : RationalHomology.coefficient ⟶ coordinates (J × Fin 2) :=
  ∑ i : Fin n, (ModuleCat.ofHom (RationalHomology.coordinateSingle _ (cycleStartDart e r i)) -
    ModuleCat.ofHom (RationalHomology.coordinateSingle _ (cycleFinishDart e r i)))

omit [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace J] [DiscreteTopology J]
  [Finite V] [Finite J] [T2Space X] in
lemma cycleMorphism_start_value (i : Fin n) :
    cycleMorphism e r 1 (cycleStartDart e r i) = 1 := by
  classical
  simp only [cycleMorphism, ModuleCat.hom_sum, LinearMap.sum_apply, Finset.sum_apply,
    ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.hom_ofHom]
  rw [Finset.sum_eq_single i]
  · cases hi : r i <;>
      simp [cycleStartDart, cycleFinishDart, hi, RationalHomology.coordinateSingle]
  · intro k _ hki
    have hek : e k ≠ e i := fun h => hki (e.injective h)
    have hstart : cycleStartDart e r i ≠ cycleStartDart e r k := by
      intro h
      exact hek (congrArg Prod.fst h).symm
    have hfinish : cycleStartDart e r i ≠ cycleFinishDart e r k := by
      intro h
      exact hek (congrArg Prod.fst h).symm
    simp [RationalHomology.coordinateSingle, hstart, hfinish]
  · exact fun h => (h (Finset.mem_univ i)).elim

variable (hstart : ∀ i, endpoint d (cycleStartDart e r i) = v i)
variable (hfinish : ∀ i, endpoint d (cycleFinishDart e r i) = v (finRotate n i))

include hstart hfinish in
lemma cycleMorphism_endpointMatrix : cycleMorphism e r ≫ endpointMatrix d = 0 := by
  apply biprod.hom_ext
  · rw [Category.assoc, endpointMatrix_fst]
    simp only [cycleMorphism, Preadditive.sum_comp, Preadditive.sub_comp,
      ← ModuleCat.ofHom_comp, RationalHomology.finitePushforward_single,
      hstart, hfinish, Finset.sum_sub_distrib]
    have he : (∑ i : Fin n, ModuleCat.ofHom
        (RationalHomology.coordinateSingle V (v (finRotate n i)))) =
        ∑ i : Fin n, ModuleCat.ofHom (RationalHomology.coordinateSingle V (v i)) :=
      Equiv.sum_comp (finRotate n)
        (fun i => ModuleCat.ofHom (RationalHomology.coordinateSingle V (v i)))
    rw [he, sub_self]
    exact (Limits.zero_comp).symm
  · rw [Category.assoc, endpointMatrix_snd]
    simp only [cycleMorphism, Preadditive.sum_comp, Preadditive.sub_comp,
      Preadditive.comp_neg, ← ModuleCat.ofHom_comp,
      RationalHomology.finitePushforward_single, cycleStartDart, cycleFinishDart,
      sub_self, Finset.sum_const_zero, Limits.zero_comp, neg_zero]

/-- The genuine signed cycle in the existing kernel, with its proof supplied above. -/
def cycleKernelVector : LinearMap.ker (endpointMatrix d).hom :=
  ⟨cycleMorphism e r 1, by
    have he := congrArg (fun k => k (1 : ℚ)) (cycleMorphism_endpointMatrix d e v r hstart hfinish)
    exact he⟩

end WP.Topology.RationalNativeGraph

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces
open WP.Topology.RationalNativeGraph

variable (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o : ℍ)
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
variable (c : ℂ) (hc : c ∈ interior (affineRegion f))

def cyclicUpstairsVertex (i : Fin (affineVertices f).card) :
    fundamentalVertices Γ C o f := by
  let x : affineRegion f := ⟨orderedAffineVertex f c hc i,
    (orderedAffineVertex_extreme f c hc i).1⟩
  refine ⟨(fundamentalKleinHomeomorph Γ C o f hmodel).symm x, ?_⟩
  rw [mem_fundamentalVertices, fundamentalKleinHomeomorph_symm_coe]
  exact orderedAffineVertex_extreme f c hc i

lemma cyclicUpstairsVertex_klein (i : Fin (affineVertices f).card) :
    klein (cyclicUpstairsVertex Γ C o f hmodel c hc i).val = orderedAffineVertex f c hc i :=
  fundamentalKleinHomeomorph_symm_coe Γ C o f hmodel _

def cyclicNativeReverse (i : Fin (affineVertices f).card) : Bool := by
  classical
  exact decide (faceStart f hcompact (cyclicTrueFace f hcompact c hc i) ≠
    orderedAffineVertex f c hc i)

lemma cyclicNativeReverse_endpoints (i : Fin (affineVertices f).card) :
    (if cyclicNativeReverse f hcompact c hc i then
      faceFinish f hcompact (cyclicTrueFace f hcompact c hc i)
    else faceStart f hcompact (cyclicTrueFace f hcompact c hc i)) =
      orderedAffineVertex f c hc i ∧
    (if cyclicNativeReverse f hcompact c hc i then
      faceStart f hcompact (cyclicTrueFace f hcompact c hc i)
    else faceFinish f hcompact (cyclicTrueFace f hcompact c hc i)) =
      orderedAffineVertex f c hc (finRotate (affineVertices f).card i) := by
  classical
  rcases cyclicFace_native_endpoints f hcompact c hc i with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simp [cyclicNativeReverse, ha, hb]
  · have hn : faceStart f hcompact (cyclicTrueFace f hcompact c hc i) ≠
        orderedAffineVertex f c hc i := by
      rw [ha]
      exact (orderedAffineVertex_adjacent_ne f hcompact c hc i).symm
    have hr : cyclicNativeReverse f hcompact c hc i = true := by
      simp [cyclicNativeReverse, hn]
    simpa only [hr, ↓reduceIte] using And.intro hb ha

lemma upstairs_start_klein (j : TrueFace f) :
    klein (start (upstairsFrontierGraph Γ C o f hcompact hmodel) j).val =
      faceStart f hcompact j := by
  have h := congrArg (fun x : WP.Topology.RationalNativeGraph.Space
      (upstairsFrontierGraph Γ C o f hcompact hmodel) =>
    klein x.val.val) (start_value (upstairsFrontierGraph Γ C o f hcompact hmodel) j)
  change klein (start (upstairsFrontierGraph Γ C o f hcompact hmodel) j).val =
    klein (nativeFaceArc Γ C o f hcompact hmodel j 0) at h
  simpa only [klein_nativeFaceArc, Set.Icc.coe_zero, AffineMap.lineMap_apply_zero] using h

lemma upstairs_finish_klein (j : TrueFace f) :
    klein (finish (upstairsFrontierGraph Γ C o f hcompact hmodel) j).val =
      faceFinish f hcompact j := by
  have h := congrArg (fun x : WP.Topology.RationalNativeGraph.Space
      (upstairsFrontierGraph Γ C o f hcompact hmodel) =>
    klein x.val.val) (finish_value (upstairsFrontierGraph Γ C o f hcompact hmodel) j)
  change klein (finish (upstairsFrontierGraph Γ C o f hcompact hmodel) j).val =
    klein (nativeFaceArc Γ C o f hcompact hmodel j 1) at h
  simpa only [klein_nativeFaceArc, Set.Icc.coe_one, AffineMap.lineMap_apply_one] using h

lemma actualCycle_start_endpoint (i : Fin (affineVertices f).card) :
    endpoint (upstairsFrontierGraph Γ C o f hcompact hmodel)
      (cycleStartDart (cyclicTrueFaceEquiv f hcompact c hc)
        (cyclicNativeReverse f hcompact c hc) i) =
      cyclicUpstairsVertex Γ C o f hmodel c hc i := by
  apply Subtype.ext
  apply Subtype.ext
  apply klein_injective
  rw [cyclicUpstairsVertex_klein]
  have h := (cyclicNativeReverse_endpoints f hcompact c hc i).1
  cases hr : cyclicNativeReverse f hcompact c hc i
  · simpa [endpoint, cycleStartDart, hr, upstairs_start_klein, cyclicTrueFaceEquiv] using h
  · simpa [endpoint, cycleStartDart, hr, upstairs_finish_klein, cyclicTrueFaceEquiv] using h

lemma actualCycle_finish_endpoint (i : Fin (affineVertices f).card) :
    endpoint (upstairsFrontierGraph Γ C o f hcompact hmodel)
      (cycleFinishDart (cyclicTrueFaceEquiv f hcompact c hc)
        (cyclicNativeReverse f hcompact c hc) i) =
      cyclicUpstairsVertex Γ C o f hmodel c hc (finRotate (affineVertices f).card i) := by
  apply Subtype.ext
  apply Subtype.ext
  apply klein_injective
  rw [cyclicUpstairsVertex_klein]
  have h := (cyclicNativeReverse_endpoints f hcompact c hc i).2
  cases hr : cyclicNativeReverse f hcompact c hc i
  · simpa [endpoint, cycleFinishDart, hr, upstairs_finish_klein, cyclicTrueFaceEquiv] using h
  · simpa [endpoint, cycleFinishDart, hr, upstairs_start_klein, cyclicTrueFaceEquiv] using h

end WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces
open WP.Topology WP.Topology.RationalNativeGraph

variable (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o : ℍ)
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
variable (c : ℂ) (hc : c ∈ interior (affineRegion f))

local instance : TopologicalSpace (TrueFace f) := ⊥
local instance : DiscreteTopology (TrueFace f) := ⟨rfl⟩

/-- This is a cycle in the actual old MV kernel of the full upstairs frontier. -/
def actualFrontierCycleKernel :
    LinearMap.ker (endpointMatrix (upstairsFrontierGraph Γ C o f hcompact hmodel)).hom :=
  cycleKernelVector (upstairsFrontierGraph Γ C o f hcompact hmodel)
    (cyclicTrueFaceEquiv f hcompact c hc) (cyclicUpstairsVertex Γ C o f hmodel c hc)
    (cyclicNativeReverse f hcompact c hc)
    (actualCycle_start_endpoint Γ C o f hcompact hmodel c hc)
    (actualCycle_finish_endpoint Γ C o f hcompact hmodel c hc)

lemma actualFrontierCycleKernel_ne_zero :
    actualFrontierCycleKernel Γ C o f hcompact hmodel c hc ≠ 0 := by
  let i : Fin (affineVertices f).card :=
    ⟨0, by have h := three_le_affineVertices f hcompact c hc; omega⟩
  intro hzero
  have he := congrArg (fun z : LinearMap.ker
      (endpointMatrix (upstairsFrontierGraph Γ C o f hcompact hmodel)).hom =>
    z.val (cycleStartDart (cyclicTrueFaceEquiv f hcompact c hc)
      (cyclicNativeReverse f hcompact c hc) i)) hzero
  change cycleMorphism (cyclicTrueFaceEquiv f hcompact c hc)
    (cyclicNativeReverse f hcompact c hc) 1
      (cycleStartDart (cyclicTrueFaceEquiv f hcompact c hc)
        (cyclicNativeReverse f hcompact c hc) i) = 0 at he
  rw [cycleMorphism_start_value] at he
  exact one_ne_zero he

/-- The actual native singular H₁ class corresponding to the explicit signed cycle. -/
def actualFrontierCycle :
    graphHomology (upstairsFrontierGraph Γ C o f hcompact hmodel) 1 :=
  (firstKernelEquiv (upstairsFrontierGraph Γ C o f hcompact hmodel)).symm
    (actualFrontierCycleKernel Γ C o f hcompact hmodel c hc)

lemma actualFrontierCycle_delta :
    deltaCoordinates (upstairsFrontierGraph Γ C o f hcompact hmodel)
      (actualFrontierCycle Γ C o f hcompact hmodel c hc) =
    cycleMorphism (cyclicTrueFaceEquiv f hcompact c hc)
      (cyclicNativeReverse f hcompact c hc) 1 := by
  exact congrArg Subtype.val
    ((firstKernelEquiv (upstairsFrontierGraph Γ C o f hcompact hmodel)).apply_symm_apply
      (actualFrontierCycleKernel Γ C o f hcompact hmodel c hc))

lemma actualFrontierCycle_ne_zero : actualFrontierCycle Γ C o f hcompact hmodel c hc ≠ 0 := by
  intro hzero
  apply actualFrontierCycleKernel_ne_zero Γ C o f hcompact hmodel c hc
  have he := congrArg (firstKernelEquiv (upstairsFrontierGraph Γ C o f hcompact hmodel)) hzero
  rw [actualFrontierCycle, LinearEquiv.apply_symm_apply, map_zero] at he
  exact he

/-- The old arbitrary sphere coordinate and this cycle basis need only a nonzero scalar. -/
lemma actualFrontierCycle_spans
    (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
    (hF : ∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1)
    (x : graphHomology (upstairsFrontierGraph Γ C o f hcompact hmodel) 1) :
    ∃ a : ℚ, a • actualFrontierCycle Γ C o f hcompact hmodel c hc = x := by
  have hd : Module.finrank ℚ
      (graphHomology (upstairsFrontierGraph Γ C o f hcompact hmodel) 1) = 1 := by
    rw [(frontierH1Coordinates Γ C o f hcompact hmodel e hF).toLinearEquiv.finrank_eq]
    exact Module.finrank_self ℚ
  exact exists_smul_eq_of_finrank_eq_one hd
    (actualFrontierCycle_ne_zero Γ C o f hcompact hmodel c hc) x

end WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.Topology.RationalNativeGraph

variable {J J' : Type} [Finite J] {n : ℕ} (e : Fin n ≃ J) (r : Fin n → Bool)
variable (edgeMap : J → J') (reverse : J → Bool)

/-- A target edge with exactly one source edge receives the actual signed coefficient ±1. -/
lemma cyclePushforward_single_edge (j : J') (i₀ : Fin n)
    (hunique : ∀ i, edgeMap (e i) = j ↔ i = i₀) :
    let z := RationalHomology.finitePushforward (J × Fin 2) (J' × Fin 2)
      (signedDartMap edgeMap reverse) (cycleMorphism e r 1)
    z (j, 0) = 1 ∨ z (j, 0) = -1 := by
  classical
  have he : cycleMorphism e r ≫ ModuleCat.ofHom
      (RationalHomology.finitePushforward (J × Fin 2) (J' × Fin 2)
        (signedDartMap edgeMap reverse)) =
      ∑ i : Fin n,
        (ModuleCat.ofHom (RationalHomology.coordinateSingle _
          (signedDartMap edgeMap reverse (cycleStartDart e r i))) -
        ModuleCat.ofHom (RationalHomology.coordinateSingle _
          (signedDartMap edgeMap reverse (cycleFinishDart e r i)))) := by
    simp only [cycleMorphism, Preadditive.sum_comp, Preadditive.sub_comp,
      ← ModuleCat.ofHom_comp, RationalHomology.finitePushforward_single]
  have hv := congrArg (fun k => k (1 : ℚ) (j, 0)) he
  change RationalHomology.finitePushforward (J × Fin 2) (J' × Fin 2)
    (signedDartMap edgeMap reverse) (cycleMorphism e r 1) (j, 0) = _ at hv
  simp only [ModuleCat.hom_ofHom, ModuleCat.hom_sum,
    LinearMap.sum_apply, Finset.sum_apply, ModuleCat.hom_sub, LinearMap.sub_apply] at hv
  rw [Finset.sum_eq_single i₀] at hv
  · dsimp only
    rw [hv]
    have hj : edgeMap (e i₀) = j := (hunique i₀).mpr rfl
    cases hr : r i₀ <;> cases hd : reverse (e i₀) <;>
      norm_num [signedDartMap, cycleStartDart, cycleFinishDart,
        RationalHomology.coordinateSingle, hr, hd, hj]
  · intro i _ hi
    have hj : edgeMap (e i) ≠ j := fun h => hi ((hunique i).mp h)
    simp [RationalHomology.coordinateSingle, signedDartMap, cycleStartDart,
      cycleFinishDart, Ne.symm hj]
  · exact fun h => (h (Finset.mem_univ i₀)).elim

end WP.Topology.RationalNativeGraph
