import Papers.WP.Proof.Geometry.ActualPolygonVertexFiberEqvGen
import Papers.WP.Proof.Geometry.ActualCompactConvexClosedBoundaryCycle

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Topology.RationalNativeGraph

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
variable (hgeo : LocallyGeodesicBoundary C)
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
variable (hcenter : klein o ∈ interior (affineRegion f))

/-- The actual cyclic projected edge, retaining the original ordered labels. -/
def cyclicProjectedIndex (i : Fin (affineVertices f).card) : ProjectedFace Γ C o f :=
  trueFaceProjectionIndex Γ C o f (cyclicTrueFace f hcompact (klein o) hcenter i)

/-- Only nonphysical original labels belong to this finite seam set. -/
def actualSeamSet : Finset (Fin (affineVertices f).card) := by
  classical
  exact Finset.univ.filter (fun i => ¬ (cyclicProjectedIndex Γ C o f hcompact hcenter i).val ⊆
    boundary Γ C)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma mem_actualSeamSet (i : Fin (affineVertices f).card) :
    i ∈ actualSeamSet Γ C o f hcompact hcenter ↔
      ¬ (cyclicProjectedIndex Γ C o f hcompact hcenter i).val ⊆ boundary Γ C := by
  classical
  simp only [actualSeamSet, Finset.mem_filter, Finset.mem_univ, true_and]

include hInv hc hconv ho hgeo hmodel in
lemma actual_seam_cyclic_fiber_card_two (i : Fin (affineVertices f).card)
    (hi : i ∈ actualSeamSet Γ C o f hcompact hcenter) :
    Nat.card {j : Fin (affineVertices f).card //
      cyclicProjectedIndex Γ C o f hcompact hcenter j =
        cyclicProjectedIndex Γ C o f hcompact hcenter i} = 2 := by
  let j := cyclicProjectedIndex Γ C o f hcompact hcenter i
  let e := (cyclicTrueFaceEquiv f hcompact (klein o) hcenter).subtypeEquiv
    (p := fun k => cyclicProjectedIndex Γ C o f hcompact hcenter k = j)
    (q := fun d => trueFaceProjectionIndex Γ C o f d = j) (fun _ => Iff.rfl)
  rw [Nat.card_congr e, projected_face_fiber_exact_card Γ C o hInv hc hconv ho hgeo
    f hcompact hmodel, ite_eq_right ((mem_actualSeamSet Γ C o f hcompact hcenter i).mp hi)]

include hInv hc hconv ho hgeo hmodel in
lemma existsUnique_actual_seam_mate (i : Fin (affineVertices f).card)
    (hi : i ∈ actualSeamSet Γ C o f hcompact hcenter) :
    ∃! j, cyclicProjectedIndex Γ C o f hcompact hcenter j =
      cyclicProjectedIndex Γ C o f hcompact hcenter i ∧ j ≠ i := by
  let x : {j // cyclicProjectedIndex Γ C o f hcompact hcenter j =
    cyclicProjectedIndex Γ C o f hcompact hcenter i} := ⟨i, rfl⟩
  obtain ⟨y, hy, hu⟩ := (Nat.card_eq_two_iff' x).mp
    (actual_seam_cyclic_fiber_card_two Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i hi)
  refine ⟨y.val, ⟨y.property, fun h => hy (Subtype.ext h)⟩, ?_⟩
  intro j hj
  exact congrArg Subtype.val (hu ⟨j, hj.1⟩ (fun he => hj.2 (congrArg Subtype.val he)))

def actualPartialMateMap (i : Fin (affineVertices f).card) : Fin (affineVertices f).card := by
  classical
  exact if hi : i ∈ actualSeamSet Γ C o f hcompact hcenter then
    (existsUnique_actual_seam_mate Γ C o hInv hc hconv ho hgeo f hcompact hmodel
      hcenter i hi).choose
  else i

lemma actualPartialMateMap_seam (i : Fin (affineVertices f).card)
    (hi : i ∈ actualSeamSet Γ C o f hcompact hcenter) :
    cyclicProjectedIndex Γ C o f hcompact hcenter
        (actualPartialMateMap Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i) =
      cyclicProjectedIndex Γ C o f hcompact hcenter i ∧
    actualPartialMateMap Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i ≠ i := by
  classical
  simp only [actualPartialMateMap, dite_eq_left hi]
  exact (existsUnique_actual_seam_mate Γ C o hInv hc hconv ho hgeo f hcompact hmodel
    hcenter i hi).choose_spec.1

lemma actualPartialMateMap_physical (i : Fin (affineVertices f).card)
    (hi : i ∉ actualSeamSet Γ C o f hcompact hcenter) :
    actualPartialMateMap Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i = i := by
  classical
  simp only [actualPartialMateMap, dite_eq_right hi]

lemma actualPartialMateMap_mem (i : Fin (affineVertices f).card)
    (hi : i ∈ actualSeamSet Γ C o f hcompact hcenter) :
    actualPartialMateMap Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i ∈
      actualSeamSet Γ C o f hcompact hcenter := by
  rw [mem_actualSeamSet, (actualPartialMateMap_seam Γ C o hInv hc hconv ho hgeo f hcompact
    hmodel hcenter i hi).1]
  exact (mem_actualSeamSet Γ C o f hcompact hcenter i).mp hi

lemma actualPartialMateMap_involutive : Function.Involutive
    (actualPartialMateMap Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter) := by
  intro i
  by_cases hi : i ∈ actualSeamSet Γ C o f hcompact hcenter
  · let j := actualPartialMateMap Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i
    have hj : j ∈ actualSeamSet Γ C o f hcompact hcenter :=
      actualPartialMateMap_mem Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i hi
    have hs := actualPartialMateMap_seam Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i hi
    have hu := (existsUnique_actual_seam_mate Γ C o hInv hc hconv ho hgeo f hcompact hmodel
      hcenter j hj).choose_spec.2 i ⟨hs.1.symm, Ne.symm hs.2⟩
    have he : actualPartialMateMap Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter j =
        (existsUnique_actual_seam_mate Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter
          j hj).choose := by
      classical
      simp only [actualPartialMateMap, dite_eq_left hj]
    exact he.trans hu.symm
  · rw [actualPartialMateMap_physical Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i hi,
      actualPartialMateMap_physical Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i hi]

/-- Physical labels are fixed, but are excluded from the edge-identification relation. -/
def actualPartialMate : Equiv.Perm (Fin (affineVertices f).card) :=
  (actualPartialMateMap_involutive Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter).toPerm
    (actualPartialMateMap Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter)

lemma actualPartialMate_unique (i j : Fin (affineVertices f).card)
    (hi : i ∈ actualSeamSet Γ C o f hcompact hcenter) (hji : j ≠ i)
    (hs : cyclicProjectedIndex Γ C o f hcompact hcenter j =
      cyclicProjectedIndex Γ C o f hcompact hcenter i) :
    j = actualPartialMate Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i := by
  have he := (existsUnique_actual_seam_mate Γ C o hInv hc hconv ho hgeo f hcompact hmodel
    hcenter i hi).choose_spec.2 j ⟨hs, hji⟩
  classical
  change j = actualPartialMateMap Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i
  rw [actualPartialMateMap, dite_eq_left hi]
  exact he

/-- The cyclic native arc still uses the original K and original finite face labels. -/
def actualCyclicNativeArc (i : Fin (affineVertices f).card) (t : I) : fundamentalDomain Γ C o :=
  nativeFaceArc Γ C o f hcompact hmodel (cyclicTrueFace f hcompact (klein o) hcenter i)
    (turn (cyclicNativeReverse f hcompact (klein o) hcenter i) t)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma actualCyclicNativeArc_zero (i : Fin (affineVertices f).card) :
    actualCyclicNativeArc Γ C o f hcompact hmodel hcenter i 0 =
      orderedFundamentalVertex Γ C o f hmodel hcenter i := by
  apply Subtype.ext
  apply klein_injective
  rw [klein_orderedFundamentalVertex]
  exact cyclicStartParameter_klein Γ C o f hcompact hmodel hcenter i

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma actualCyclicNativeArc_one (i : Fin (affineVertices f).card) :
    actualCyclicNativeArc Γ C o f hcompact hmodel hcenter i 1 =
      orderedFundamentalVertex Γ C o f hmodel hcenter (finRotate (affineVertices f).card i) := by
  apply Subtype.ext
  apply klein_injective
  rw [klein_orderedFundamentalVertex]
  exact cyclicFinishParameter_klein Γ C o f hcompact hmodel hcenter i

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma actualCyclicNativeArc_continuous (i : Fin (affineVertices f).card) :
    Continuous (actualCyclicNativeArc Γ C o f hcompact hmodel hcenter i) :=
  (nativeFaceArc_continuous Γ C o f hcompact hmodel _).comp (continuous_turn _)

lemma actualPartialMate_seam (i : Fin (affineVertices f).card)
    (hi : i ∈ actualSeamSet Γ C o f hcompact hcenter) :
    cyclicProjectedIndex Γ C o f hcompact hcenter
        (actualPartialMate Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i) =
      cyclicProjectedIndex Γ C o f hcompact hcenter i ∧
    actualPartialMate Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i ≠ i :=
  actualPartialMateMap_seam Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i hi

lemma actualPartialMate_physical (i : Fin (affineVertices f).card)
    (hi : i ∉ actualSeamSet Γ C o f hcompact hcenter) :
    actualPartialMate Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i = i :=
  actualPartialMateMap_physical Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i hi

/-- The actual cyclic dart swap fixes the full affine parameter reversal, not only its sign. -/
lemma actualPartialMate_parameter (i : Fin (affineVertices f).card)
    (hi : i ∈ actualSeamSet Γ C o f hcompact hcenter) (t : I) :
    turn (frontierReverse Γ C o hInv hc f hcompact hmodel
        (cyclicTrueFace f hcompact (klein o) hcenter i))
      (turn (cyclicNativeReverse f hcompact (klein o) hcenter i) t) =
    turn (frontierReverse Γ C o hInv hc f hcompact hmodel
        (cyclicTrueFace f hcompact (klein o) hcenter
          (actualPartialMate Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i)))
      (turn (cyclicNativeReverse f hcompact (klein o) hcenter
        (actualPartialMate Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i))
        (unitInterval.symm t)) := by
  let j := actualPartialMate Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i
  have hs := actualPartialMate_seam Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i hi
  have hpair := cyclic_projected_dart_swap Γ C o hInv hc f hcompact hmodel hcenter
    i j (Ne.symm hs.2) hs.1.symm
  have he := congrArg Prod.snd hpair.1
  cases hi' : cyclicNativeReverse f hcompact (klein o) hcenter i <;>
    cases hj' : cyclicNativeReverse f hcompact (klein o) hcenter j <;>
    cases he' : frontierReverse Γ C o hInv hc f hcompact hmodel
      (cyclicTrueFace f hcompact (klein o) hcenter i) <;>
    cases hd' : frontierReverse Γ C o hInv hc f hcompact hmodel
      (cyclicTrueFace f hcompact (klein o) hcenter j) <;>
    simp_all [cycleStartDart, cycleFinishDart, signedDartMap, cyclicTrueFaceEquiv, turn]

variable (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
variable (hF : ∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1)

/-- The same H straightens every actual seam identification to the standard reversal. -/
lemma actualPartialMate_straightened_arc (i : Fin (affineVertices f).card)
    (hi : i ∈ actualSeamSet Γ C o f hcompact hcenter) (t : I) :
    fundamentalProjection Γ C o
        ((affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF).symm
          (actualCyclicNativeArc Γ C o f hcompact hmodel hcenter i t)) =
      fundamentalProjection Γ C o
        ((affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF).symm
          (actualCyclicNativeArc Γ C o f hcompact hmodel hcenter
            (actualPartialMate Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i)
            (unitInterval.symm t))) := by
  simp only [actualCyclicNativeArc]
  rw [affineSideParameter_projection_arc, affineSideParameter_projection_arc]
  have hs := actualPartialMate_seam Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i hi
  change actualNativeArc Γ C o f hcompact hmodel (cyclicProjectedIndex Γ C o f hcompact hcenter i)
    _ = actualNativeArc Γ C o f hcompact hmodel
      (cyclicProjectedIndex Γ C o f hcompact hcenter _) _
  rw [hs.1]
  exact congrArg (actualNativeArc Γ C o f hcompact hmodel
    (cyclicProjectedIndex Γ C o f hcompact hcenter i))
      (actualPartialMate_parameter Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i hi t)

end WP.Geometry.HyperbolicModel.ConvexDomain
