import Papers.WP.Proof.Geometry.ActualPartialSeamMatching
import Papers.WP.Proof.Geometry.CyclicArcCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.GaugeRescale

set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric _root_.Topology

namespace WP.Topology.StandardPolygonDisk
open WP.Geometry.HyperbolicModel.ConvexDomain

/-- A proved norm-model bridge; the given actual CW disk witness is not reselected. -/
theorem exists_complexPiDiskHomeomorph :
    ∃ N : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : Fin 2 → ℝ) 1,
      (∀ z, (N z).val ∈ ball 0 1 ↔ z.val ∈ ball 0 1) ∧
      (∀ z, (N z).val ∈ sphere 0 1 ↔ z.val ∈ sphere 0 1) := by
  let F := fundamentalCoordinates
  let S : Set (Fin 2 → ℝ) := F '' closedBall (0 : ℂ) 1
  have hS : IsCompact S := (isCompact_closedBall (0 : ℂ) 1).image F.continuous
  have hconv : Convex ℝ S := (convex_closedBall (0 : ℂ) 1).linear_image F.toLinearMap
  have hU : IsOpen (F '' ball (0 : ℂ) 1) := F.toHomeomorph.isOpenMap _ isOpen_ball
  have hsub : F '' ball (0 : ℂ) 1 ⊆ S := Set.image_mono ball_subset_closedBall
  have hne : (interior S).Nonempty :=
    ⟨F 0, interior_maximal hsub hU ⟨0, mem_ball_self one_pos, rfl⟩⟩
  obtain ⟨g, hI, hCl, hFront⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hS.isBounded
  have hClosed : g '' S = closedBall 0 1 := by
    simpa only [hS.isClosed.closure_eq] using hCl
  let N : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : Fin 2 → ℝ) 1 :=
    (F.toHomeomorph.isEmbedding.homeomorphImage (closedBall (0 : ℂ) 1)).trans
      ((g.isEmbedding.homeomorphImage S).trans (Homeomorph.setCongr hClosed))
  have he (z : closedBall (0 : ℂ) 1) : (N z).val = g (F z.val) := rfl
  have hFOpen : IsOpenMap (F : ℂ → (Fin 2 → ℝ)) := F.toHomeomorph.isOpenMap
  have hi : F ⁻¹' interior S = ball (0 : ℂ) 1 := by
    rw [hFOpen.preimage_interior_eq_interior_preimage F.continuous]
    change interior (F ⁻¹' (F '' closedBall (0 : ℂ) 1)) = _
    rw [Set.preimage_image_eq _ F.injective, interior_closedBall _ one_ne_zero]
  have hf : F ⁻¹' frontier S = sphere (0 : ℂ) 1 := by
    rw [hFOpen.preimage_frontier_eq_frontier_preimage F.continuous]
    change frontier (F ⁻¹' (F '' closedBall (0 : ℂ) 1)) = _
    rw [Set.preimage_image_eq _ F.injective, frontier_closedBall _ one_ne_zero]
  refine ⟨N, ?_, ?_⟩
  · intro z
    rw [he, ← hI, g.injective.mem_set_image]
    exact Set.ext_iff.mp hi z.val
  · intro z
    rw [he, ← hFront, g.injective.mem_set_image]
    exact Set.ext_iff.mp hf z.val

def complexPiDiskHomeomorph : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : Fin 2 → ℝ) 1 :=
  exists_complexPiDiskHomeomorph.choose

lemma complexPiDiskHomeomorph_ball (z : closedBall (0 : ℂ) 1) :
    (complexPiDiskHomeomorph z).val ∈ ball 0 1 ↔ z.val ∈ ball 0 1 :=
  exists_complexPiDiskHomeomorph.choose_spec.1 z

lemma complexPiDiskHomeomorph_sphere (z : closedBall (0 : ℂ) 1) :
    (complexPiDiskHomeomorph z).val ∈ sphere 0 1 ↔ z.val ∈ sphere 0 1 :=
  exists_complexPiDiskHomeomorph.choose_spec.2 z

def complexPiSphereHomeomorph : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : Fin 2 → ℝ) 1 where
  toFun z := ⟨complexPiDiskHomeomorph ⟨z.val, sphere_subset_closedBall z.property⟩,
    (complexPiDiskHomeomorph_sphere _).mpr z.property⟩
  invFun z := ⟨(complexPiDiskHomeomorph.symm
    ⟨z.val, sphere_subset_closedBall z.property⟩).val,
    (complexPiDiskHomeomorph_sphere _).mp (by
      simpa only [Homeomorph.apply_symm_apply] using z.property)⟩
  left_inv z := by
    apply Subtype.ext
    change (complexPiDiskHomeomorph.symm
      (complexPiDiskHomeomorph ⟨z.val, sphere_subset_closedBall z.property⟩)).val = z.val
    exact congrArg Subtype.val (complexPiDiskHomeomorph.symm_apply_apply _)
  right_inv z := by
    apply Subtype.ext
    change (complexPiDiskHomeomorph
      (complexPiDiskHomeomorph.symm ⟨z.val, sphere_subset_closedBall z.property⟩)).val = z.val
    exact congrArg Subtype.val (complexPiDiskHomeomorph.apply_symm_apply _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end WP.Topology.StandardPolygonDisk


namespace WP.Topology.CyclicArcCircle
open WP.External.FiniteCyclicIntervalGeometry

lemma circleArcHomeomorph_segment_value
    {α X : Type*} [Fintype α] [TopologicalSpace X] [T2Space X]
    (τ : Equiv.Perm α) (hτ : τ.IsCycleOn univ) (x : α) (f : α → unitInterval → X)
    (hf : ∀ a, Continuous (f a)) (hjoin : ∀ a, f a 1 = f (τ a) 0)
    (hfib : ∀ a b : α × unitInterval, f a.1 a.2 = f b.1 b.2 → CyclicFiber τ a b)
    (j : Fin (Fintype.card α)) (t : unitInterval) :
    (circleArcHomeomorph τ hτ x f hf hjoin hfib
      (WP.Topology.FiniteCyclicInterval.segmentMap (Fintype.card α) (j, t))).val =
      f (cycleEnumeration τ hτ x j) t := by
  change (polygonArcRangeMap τ hτ x f hjoin
    (WP.Topology.FiniteCyclicInterval.circleHomeomorph (Fintype.card α)
      (cycle_card_pos x)
        (WP.Topology.FiniteCyclicInterval.segmentMap (Fintype.card α) (j, t)))).val = _
  unfold WP.Topology.FiniteCyclicInterval.segmentMap
  rw [WP.Topology.FiniteCyclicInterval.circleHomeomorph_segment]
  rfl

end WP.Topology.CyclicArcCircle

namespace WP.Topology.StandardPolygonDisk

def standardDiskArc (n : ℕ) (i : Fin n) (t : unitInterval) : closedBall (0 : ℂ) 1 :=
  ⟨(AddCircle.homeomorphCircle one_ne_zero
    (WP.Topology.FiniteCyclicInterval.segmentMap n (i, t))).val,
    sphere_subset_closedBall (AddCircle.homeomorphCircle one_ne_zero
      (WP.Topology.FiniteCyclicInterval.segmentMap n (i, t))).property⟩

lemma standardDiskArc_sphere (n : ℕ) (i : Fin n) (t : unitInterval) :
    (standardDiskArc n i t).val ∈ sphere (0 : ℂ) 1 :=
  (AddCircle.homeomorphCircle one_ne_zero
    (WP.Topology.FiniteCyclicInterval.segmentMap n (i, t))).property

lemma standardDiskArc_continuous (n : ℕ) (i : Fin n) :
    Continuous (standardDiskArc n i) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp ((AddCircle.homeomorphCircle one_ne_zero).continuous.comp
    ((WP.Topology.FiniteCyclicInterval.continuous_segmentMap n).comp
      (continuous_const.prodMk continuous_id)))

lemma standardDiskArc_cover (n : ℕ) (hn : 0 < n) (z : sphere (0 : ℂ) 1) :
    ∃ i t, (standardDiskArc n i t).val = z.val := by
  obtain ⟨⟨i, t⟩, he⟩ := WP.Topology.FiniteCyclicInterval.segmentMap_surjective n hn
    ((AddCircle.homeomorphCircle one_ne_zero).symm z)
  refine ⟨i, t, ?_⟩
  change (AddCircle.homeomorphCircle one_ne_zero
    (WP.Topology.FiniteCyclicInterval.segmentMap n (i, t))).val = z.val
  rw [he, Homeomorph.apply_symm_apply]

lemma standardDiskArc_endpoint (n : ℕ) (hn : 0 < n) (i : Fin n) :
    standardDiskArc n i 1 = standardDiskArc n (finRotate n i) 0 := by
  have he : WP.External.FiniteCyclicIntervalGeometry.next n hn i = finRotate n i := by
    let : NeZero n := ⟨hn.ne'⟩
    apply Fin.ext
    simp only [WP.External.FiniteCyclicIntervalGeometry.next, finRotate_apply, Fin.val_add,
      Fin.val_one']
    exact (Nat.add_mod_mod _ _ _).symm
  apply Subtype.ext
  change (AddCircle.homeomorphCircle one_ne_zero
    (WP.Topology.FiniteCyclicInterval.segmentMap n (i, 1))).val = _
  rw [WP.Topology.FiniteCyclicInterval.segmentMap_endpoint n hn, he]
  rfl

end WP.Topology.StandardPolygonDisk

open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces
open WP.Topology WP.Topology.RationalNativeGraph WP.Topology.CyclicArcCircle
open WP.Topology.StandardPolygonDisk WP.Topology.PrescribedSphereExtension

variable (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o : ℍ)
variable {ι : Type*} [Fintype ι]
variable (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
variable (hcenter : klein o ∈ interior (affineRegion f))

lemma actualCyclicNativeArc_open_fiber (i j : Fin (affineVertices f).card)
    (s t : unitInterval) (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1)
    (he : actualCyclicNativeArc Γ C o f hcompact hmodel hcenter i s =
      actualCyclicNativeArc Γ C o f hcompact hmodel hcenter j t) : (i, s) = (j, t) := by
  have hh := upstairsNativeArc_fibers Γ C o f hcompact hmodel _ _ _ _
    ((turn_mem_open _ _).mpr ht).1 ((turn_mem_open _ _).mpr ht).2 he
  have hij := cyclicTrueFace_injective f hcompact (klein o) hcenter hh.1
  subst j
  exact Prod.ext rfl (turn_injective _ hh.2)

lemma actualOrderedVertex_injective :
    Function.Injective (orderedFundamentalVertex Γ C o f hmodel hcenter) := by
  intro i j he
  apply orderedAffineVertex_injective f (klein o) hcenter
  simpa only [klein_orderedFundamentalVertex] using
    congrArg (fun z : fundamentalDomain Γ C o => klein z.val) he

lemma actualCyclicNativeArc_fibers (a b : Fin (affineVertices f).card × unitInterval)
    (he : actualCyclicNativeArc Γ C o f hcompact hmodel hcenter a.1 a.2 =
      actualCyclicNativeArc Γ C o f hcompact hmodel hcenter b.1 b.2) :
    CyclicFiber (finRotate (affineVertices f).card) a b := by
  rcases a with ⟨i, s⟩
  rcases b with ⟨j, t⟩
  change actualCyclicNativeArc Γ C o f hcompact hmodel hcenter i s =
    actualCyclicNativeArc Γ C o f hcompact hmodel hcenter j t at he
  by_cases ht0 : t = 0
  · subst t
    by_cases hs0 : s = 0
    · subst s
      rw [actualCyclicNativeArc_zero, actualCyclicNativeArc_zero] at he
      have hij := actualOrderedVertex_injective Γ C o f hmodel hcenter he
      exact Or.inl (Prod.ext hij rfl)
    · by_cases hs1 : s = 1
      · subst s
        rw [actualCyclicNativeArc_one, actualCyclicNativeArc_zero] at he
        exact Or.inr (Or.inl ⟨rfl, rfl, actualOrderedVertex_injective Γ C o f hmodel hcenter he⟩)
      · exact Or.inl (actualCyclicNativeArc_open_fiber Γ C o f hcompact hmodel hcenter j i 0 s
          ⟨lt_of_le_of_ne s.property.1 (fun h => hs0 (Subtype.ext h.symm)),
            lt_of_le_of_ne s.property.2 (fun h => hs1 (Subtype.ext h))⟩ he.symm).symm
  · by_cases ht1 : t = 1
    · subst t
      by_cases hs0 : s = 0
      · subst s
        rw [actualCyclicNativeArc_zero, actualCyclicNativeArc_one] at he
        exact Or.inr (Or.inr ⟨rfl, rfl,
          (actualOrderedVertex_injective Γ C o f hmodel hcenter he).symm⟩)
      · by_cases hs1 : s = 1
        · subst s
          rw [actualCyclicNativeArc_one, actualCyclicNativeArc_one] at he
          exact Or.inl (Prod.ext ((finRotate _).injective
            (actualOrderedVertex_injective Γ C o f hmodel hcenter he)) rfl)
        · exact Or.inl (actualCyclicNativeArc_open_fiber Γ C o f hcompact hmodel hcenter j i 1 s
            ⟨lt_of_le_of_ne s.property.1 (fun h => hs0 (Subtype.ext h.symm)),
              lt_of_le_of_ne s.property.2 (fun h => hs1 (Subtype.ext h))⟩ he.symm).symm
    · exact Or.inl (actualCyclicNativeArc_open_fiber Γ C o f hcompact hmodel hcenter i j s t
        ⟨lt_of_le_of_ne t.property.1 (fun h => ht0 (Subtype.ext h.symm)),
          lt_of_le_of_ne t.property.2 (fun h => ht1 (Subtype.ext h))⟩ he)

lemma actualCyclicArcUnion_eq :
    arcUnion (actualCyclicNativeArc Γ C o f hcompact hmodel hcenter) =
      (upstairsFrontierGraph Γ C o f hcompact hmodel).carrier := by
  ext z
  constructor
  · intro hz
    obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hz
    exact (arc (upstairsFrontierGraph Γ C o f hcompact hmodel)
      (cyclicTrueFace f hcompact (klein o) hcenter i)
        (turn (cyclicNativeReverse f hcompact (klein o) hcenter i) t)).property
  · intro hz
    have hz' := hz
    rw [← (upstairsFrontierGraph Γ C o f hcompact hmodel).cover] at hz'
    rcases hz' with ⟨v, rfl⟩ | hz'
    · have hv : klein v.val ∈ range (orderedAffineVertex f (klein o) hcenter) := by
        rw [orderedAffineVertex_range, coe_affineVertices]
        exact (mem_fundamentalVertices Γ C o f v.val).mp v.property
      obtain ⟨i, hi⟩ := hv
      refine mem_iUnion.mpr ⟨i, 0, ?_⟩
      rw [actualCyclicNativeArc_zero]
      apply Subtype.ext
      apply klein_injective
      rw [klein_orderedFundamentalVertex]
      exact hi
    · obtain ⟨d, t, ht⟩ := mem_iUnion.mp hz'
      obtain ⟨i, hi⟩ := (cyclicTrueFaceEquiv f hcompact (klein o) hcenter).surjective d
      refine mem_iUnion.mpr ⟨i, turn (cyclicNativeReverse f hcompact (klein o) hcenter i) t, ?_⟩
      change nativeFaceArc Γ C o f hcompact hmodel _ (turn _ (turn _ t)) = z
      rw [turn_twice]
      change cyclicTrueFace f hcompact (klein o) hcenter i = d at hi
      rw [hi]
      exact ht

omit [Fintype ι] in
include o hcompact hcenter in
lemma actualCyclicRotate_isCycleOn [Finite ι] :
    (finRotate (affineVertices f).card).IsCycleOn (univ : Set (Fin (affineVertices f).card)) := by
  have hn : 2 ≤ (affineVertices f).card := by
    have := three_le_affineVertices f hcompact (klein o) hcenter
    omega
  have h := (isCycle_finRotate_of_le hn).isCycleOn
  have he : {i | finRotate (affineVertices f).card i ≠ i} =
      (univ : Set (Fin (affineVertices f).card)) := by
    ext i
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact Equiv.Perm.mem_support.mp (by
      rw [support_finRotate_of_le hn]
      exact Finset.mem_univ i)
  rwa [he] at h

def actualCyclicBoundaryCircle : AddCircle (1 : ℝ) ≃ₜ
    (upstairsFrontierGraph Γ C o f hcompact hmodel).carrier := by
  let : NeZero (affineVertices f).card :=
    ⟨by have := three_le_affineVertices f hcompact (klein o) hcenter; omega⟩
  exact (circleArcHomeomorph (finRotate (affineVertices f).card)
    (actualCyclicRotate_isCycleOn o f hcompact hcenter) 0
    (actualCyclicNativeArc Γ C o f hcompact hmodel hcenter)
    (actualCyclicNativeArc_continuous Γ C o f hcompact hmodel hcenter)
    (fun i => (actualCyclicNativeArc_one Γ C o f hcompact hmodel hcenter i).trans
      (actualCyclicNativeArc_zero Γ C o f hcompact hmodel hcenter _).symm)
    (actualCyclicNativeArc_fibers Γ C o f hcompact hmodel hcenter)).trans
      (Homeomorph.setCongr (actualCyclicArcUnion_eq Γ C o f hcompact hmodel hcenter))

omit [Fintype ι] in
lemma actualCycleEnumeration_eq [Finite ι]
    (k : Fin (Fintype.card (Fin (affineVertices f).card))) :
    haveI : NeZero (affineVertices f).card :=
      ⟨by have := three_le_affineVertices f hcompact (klein o) hcenter; omega⟩
    cycleEnumeration (finRotate (affineVertices f).card)
      (actualCyclicRotate_isCycleOn o f hcompact hcenter) 0 k =
        finCongr (Fintype.card_fin _) k := by
  let : NeZero (affineVertices f).card :=
    ⟨by have := three_le_affineVertices f hcompact (klein o) hcenter; omega⟩
  let j : Fin (affineVertices f).card := finCongr (Fintype.card_fin _) k
  change (finRotate (affineVertices f).card ^ k.val) 0 = j
  have hj : j.val = k.val := rfl
  rw [Equiv.Perm.coe_pow, ← hj, ← finCycle_eq_finRotate_iterate]
  simp only [finCycle_apply, zero_add]

lemma actualCyclicBoundaryCircle_segment (i : Fin (affineVertices f).card)
    (t : unitInterval) :
    (actualCyclicBoundaryCircle Γ C o f hcompact hmodel hcenter
      (WP.Topology.FiniteCyclicInterval.segmentMap (affineVertices f).card (i, t))).val =
      actualCyclicNativeArc Γ C o f hcompact hmodel hcenter i t := by
  let : NeZero (affineVertices f).card :=
    ⟨by have := three_le_affineVertices f hcompact (klein o) hcenter; omega⟩
  let k := (finCongr (Fintype.card_fin (affineVertices f).card)).symm i
  have he := circleArcHomeomorph_segment_value (finRotate (affineVertices f).card)
    (actualCyclicRotate_isCycleOn o f hcompact hcenter) 0
    (actualCyclicNativeArc Γ C o f hcompact hmodel hcenter)
    (actualCyclicNativeArc_continuous Γ C o f hcompact hmodel hcenter)
    (fun j => (actualCyclicNativeArc_one Γ C o f hcompact hmodel hcenter j).trans
      (actualCyclicNativeArc_zero Γ C o f hcompact hmodel hcenter _).symm)
    (actualCyclicNativeArc_fibers Γ C o f hcompact hmodel hcenter) k t
  rw [actualCycleEnumeration_eq o f hcompact hcenter] at he
  change _ = actualCyclicNativeArc Γ C o f hcompact hmodel hcenter _ t at he
  have hk : k.val = i.val := rfl
  have hs : WP.Topology.FiniteCyclicInterval.segmentMap
      (Fintype.card (Fin (affineVertices f).card)) (k, t) =
      WP.Topology.FiniteCyclicInterval.segmentMap (affineVertices f).card (i, t) := by
    simp only [WP.Topology.FiniteCyclicInterval.segmentMap, Fintype.card_fin, hk]
  rw [hs] at he
  change _ = actualCyclicNativeArc Γ C o f hcompact hmodel hcenter i t
  exact he.trans (congrArg (fun j => actualCyclicNativeArc Γ C o f hcompact hmodel
    hcenter j t) (Equiv.apply_symm_apply _ i))


/-- The actual cyclic boundary, now with the standard Euclidean sphere as source. -/
def actualComplexSphereBoundary : sphere (0 : ℂ) 1 ≃ₜ
    (upstairsFrontierGraph Γ C o f hcompact hmodel).carrier :=
  (AddCircle.homeomorphCircle one_ne_zero).symm.trans
    (actualCyclicBoundaryCircle Γ C o f hcompact hmodel hcenter)

variable (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
variable (hF : ∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1)

/-- Correct the proved cross-norm bridge at the sphere, using the same original `e`. -/
def standardDiskSphereCorrection : sphere (0 : Fin 2 → ℝ) 1 ≃ₜ
    sphere (0 : Fin 2 → ℝ) 1 :=
  complexPiSphereHomeomorph.symm.trans
    ((actualComplexSphereBoundary Γ C o f hcompact hmodel hcenter).trans
      (sphereFrontierHomeomorph Γ C o f hcompact hmodel e hF).symm)

/-- Standard Euclidean disk parameters for the given actual polygon; no new CW witness. -/
def actualStandardDiskHomeomorph : closedBall (0 : ℂ) 1 ≃ₜ fundamentalDomain Γ C o :=
  complexPiDiskHomeomorph.trans
    ((closedBallExtension
      (standardDiskSphereCorrection Γ C o f hcompact hmodel hcenter e hF)).trans e)

lemma actualStandardDiskHomeomorph_sphere (z : sphere (0 : ℂ) 1) :
    actualStandardDiskHomeomorph Γ C o f hcompact hmodel hcenter e hF
      ⟨z.val, sphere_subset_closedBall z.property⟩ =
      (actualComplexSphereBoundary Γ C o f hcompact hmodel hcenter z).val := by
  let s := complexPiSphereHomeomorph z
  let B := actualComplexSphereBoundary Γ C o f hcompact hmodel hcenter
  let sphereMap := sphereFrontierHomeomorph Γ C o f hcompact hmodel e hF
  let corr := standardDiskSphereCorrection Γ C o f hcompact hmodel hcenter e hF
  change e (closedBallExtension corr
    (complexPiDiskHomeomorph ⟨z.val, sphere_subset_closedBall z.property⟩)) = (B z).val
  have he : complexPiDiskHomeomorph ⟨z.val, sphere_subset_closedBall z.property⟩ =
      ⟨s.val, sphere_subset_closedBall s.property⟩ := rfl
  rw [he]
  have harg : closedBallExtension corr ⟨s.val, sphere_subset_closedBall s.property⟩ =
      ⟨(corr s).val, sphere_subset_closedBall (corr s).property⟩ :=
    Subtype.ext (closedBallExtension_sphere corr s)
  rw [harg]
  change (sphereMap (sphereMap.symm (B (complexPiSphereHomeomorph.symm
    (complexPiSphereHomeomorph z))))).val = (B z).val
  rw [complexPiSphereHomeomorph.symm_apply_apply, sphereMap.apply_symm_apply]

lemma actualStandardDiskHomeomorph_arc (i : Fin (affineVertices f).card)
    (t : unitInterval) :
    actualStandardDiskHomeomorph Γ C o f hcompact hmodel hcenter e hF
      (standardDiskArc (affineVertices f).card i t) =
      actualCyclicNativeArc Γ C o f hcompact hmodel hcenter i t := by
  have hs := actualStandardDiskHomeomorph_sphere Γ C o f hcompact hmodel hcenter e hF
    (AddCircle.homeomorphCircle one_ne_zero
      (WP.Topology.FiniteCyclicInterval.segmentMap (affineVertices f).card (i, t)))
  change _ = (actualCyclicBoundaryCircle Γ C o f hcompact hmodel hcenter
    ((AddCircle.homeomorphCircle one_ne_zero).symm
      (AddCircle.homeomorphCircle one_ne_zero
        (WP.Topology.FiniteCyclicInterval.segmentMap (affineVertices f).card (i, t))))).val
      at hs
  rw [Homeomorph.symm_apply_apply] at hs
  exact hs.trans (actualCyclicBoundaryCircle_segment Γ C o f hcompact hmodel hcenter i t)

lemma actualStandardDiskHomeomorph_interior
    (hI : ∀ x, (e x).val ∈ interior (fundamentalDomain Γ C o) ↔ x.val ∈ ball 0 1)
    (z : closedBall (0 : ℂ) 1) :
    (actualStandardDiskHomeomorph Γ C o f hcompact hmodel hcenter e hF z).val ∈
      interior (fundamentalDomain Γ C o) ↔ z.val ∈ ball 0 1 := by
  rw [actualStandardDiskHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply, hI]
  change radialMap _ (complexPiDiskHomeomorph z).val ∈ ball 0 1 ↔ _
  rw [mem_ball_zero_iff, norm_radialMap, ← mem_ball_zero_iff]
  exact complexPiDiskHomeomorph_ball z

end WP.Geometry.HyperbolicModel.ConvexDomain
