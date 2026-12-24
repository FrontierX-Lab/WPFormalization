import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDetachedBranch
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenNodalFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalProjectionEtaleBase

/-! Detaching a component from a nodal curve leaves smooth points at every attachment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open WP.Geometry.NodeIntersection WP.Geometry.NodeBranchFinite

local notation:max "pt " R:max => Spec (CommRingCat.of R)

variable {K : Type} [Field K] {X Z : Scheme.{0}} [IsNoetherian Z] [IsReduced X]
    (q : Z ⟶ pt K) [LocallyOfFiniteType q] (i : X ⟶ Z) [IsClosedImmersion i]

set_option maxHeartbeats 1400000 in
-- Identify both actual pullbacks over the shared étale chart before descending smoothness.
theorem smooth_intersection (hNodal : AtWorstNodal q)
    (T : Set Z) (hT : T ∈ irreducibleComponents Z) (hi : Set.range i = otherComponentSet T)
    (w : X) (hxT : i w ∈ T) : SmoothAt (i ≫ q) w := by
  let x := i w
  have hxO : x ∈ otherComponentSet T := hi ▸ Set.mem_range_self w
  have hn : ¬ SmoothAt q x := by
    intro hs
    let _ : IsDomain (Z.presheaf.stalk x) := actualSmoothAt_stalk_isDomain q x hs
    obtain ⟨B, hB, hne, hxB⟩ := hxO
    exact hne (actual_uniqueComponent_of_integralStalk x B T hB hT hxB hxT)
  obtain ⟨c⟩ := (hNodal x).resolve_left hn
  let _ : Etale c.toCurve := c.curveEtale
  let _ : Etale c.toNode := c.nodeEtale
  obtain ⟨k,y,hy⟩ := c.U.affineCover.exists_eq c.point
  let U := c.U.affineCover.X k
  let t := c.U.affineCover.f k
  let f := t ≫ c.toCurve
  let g := t ≫ c.toNode
  let _ : Etale f := inferInstanceAs (Etale (t ≫ c.toCurve))
  let _ : Etale g := inferInstanceAs (Etale (t ≫ c.toNode))
  let _ : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian f
  let _ : CompactSpace ↥U := inferInstanceAs (CompactSpace ↥(c.U.affineCover.X k))
  let _ : IsNoetherian U := ⟨⟩
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian i
  have hfy : f y = x := by change c.toCurve (t y) = x; rw [hy, c.curve_point]
  obtain ⟨V,a,hyV,ha,h⟩ := split_at_branch i f g y T hT hi (hfy.symm ▸ hxT) (hfy.symm ▸ hxO)
  let _ : IsClosedImmersion a := by rcases ha with rfl|rfl <;> infer_instance
  let _ := branch_smooth a ha
  let u := V.ι ≫ f
  let v := V.ι ≫ g
  let _ : IsReduced (pullback u i) := actualEtale_isReduced (pullback.snd u i)
  let _ : IsReduced (pullback v a) := actualEtale_isReduced (pullback.snd v a)
  obtain ⟨e,he⟩ := reducedClosedImmersion_exists_iso_of_range_eq
    (pullback.fst u i) (pullback.fst v a) h
  have eq : u ≫ q = v ≫ nodeGround K := by
    simp only [u,v,f,g,Category.assoc,c.ground_square]
  let l := pullback.snd u i
  let m := e.hom ≫ pullback.snd v a
  have hl : l ≫ i ≫ q = m ≫ a ≫ nodeGround K := by
    change pullback.snd u i ≫ i ≫ q = (e.hom ≫ pullback.snd v a) ≫ a ≫ nodeGround K
    rw [← Category.assoc, ← pullback.condition,Category.assoc,eq,← he,Category.assoc,
      Category.assoc e.hom, pullback.condition_assoc (nodeGround K)]
  let _ : SmoothOfRelativeDimension 1 (l ≫ i ≫ q) :=
    hl.symm ▸ inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (m ≫ a ≫ nodeGround K))
  obtain ⟨z,_,hz⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback u i)
    ⟨y,hyV⟩ w hfy
  exact hz ▸ actualSmoothAt_of_etaleLift (i ≫ q) l z (smoothAt_of_smooth (l ≫ i ≫ q) z)

variable [IsReduced Z]

theorem nodal (hNodal : AtWorstNodal q)
    (T : Set Z) (hT : T ∈ irreducibleComponents Z) (hi : Set.range i = otherComponentSet T)
    (hc : Set.range i ∪ T = Set.univ) : AtWorstNodal (i ≫ q) := by
  intro x
  by_cases hx : i x ∈ T
  · exact Or.inl (smooth_intersection q i hNodal T hT hi x hx)
  let W : Z.Opens := ⟨Tᶜ,(isClosed_of_mem_irreducibleComponents T hT).isOpen_compl⟩
  let u := pullback.fst i W.ι
  let v := pullback.snd i W.ι
  let _ : Surjective v := by
    constructor
    intro z
    have hz : z.val ∈ Set.range i ∪ T := hc.symm ▸ Set.mem_univ _
    obtain ⟨t,ht⟩ := hz.resolve_right z.property
    obtain ⟨w,_,hw⟩ := Scheme.exists_preimage_of_isPullback (.of_hasPullback i W.ι) t z ht
    exact ⟨w,hw⟩
  let _ : IsIso v := isIso_of_isClosedImmersion_of_surjective v
  let _ : IsOpenImmersion (u ≫ i) :=
    (show u ≫ i = v ≫ W.ι from pullback.condition).symm ▸
      inferInstanceAs (IsOpenImmersion (v ≫ W.ι))
  obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback (.of_hasPullback i W.ι)
    x ⟨i x,hx⟩ rfl
  have h : AtWorstNodal (u ≫ i ≫ q) := by
    rw [← Category.assoc]
    exact atWorstNodal_openImmersion q _ hNodal
  exact hz ▸ actualNodalPoint_of_openLift (i ≫ q) u z (h z)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach
