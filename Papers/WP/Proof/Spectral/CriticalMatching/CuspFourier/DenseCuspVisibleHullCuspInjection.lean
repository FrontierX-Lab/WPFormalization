import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspOriginalOldFrontier
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspOldCuspInjective
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspHullPeripheralPower
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeBoundaryHullCap

/-! Every actual cusp of the marked hull matches a distinct whole old
original frontier circle on the very same smooth comparison domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge FreeLoops
open WP.V5.Stage1.CorePI1 WP.Critical.ShortConfiguration.ClosedLoop
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CyclicMetric WP.V5.Stage1.CompactCoreBoundary
open WP.V5.Local.ConformalWitness.AnchoredHull

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
local instance cuspInjectionLiftDiscrete : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance cuspInjectionLiftFree : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l

local notation "Q" => OrbitSurface l.group
local notation "π" => OrbitSurface.projection l.group

/-- Read the whole native hull geodesic frontier and all actual cusps of
its cut piece against one original smooth boundary catalogue. -/
theorem actual_visible_hull_joint_old_frontier
    (D : Set Q) (x : ℍ) (hD : IsOpen D) (hx : π x ∈ D) (hConn : IsConnected D)
    (hK : IsCompact (closure D)) (hSmooth : HasNativeSmoothBoundary l.group D)
    (hNon : ¬ IsCyclic (componentGroup l.group D x))
    (F : Finset (Classes.Primitive l.group)) (z : ℍ) (hz : z ∈ cutOpen l.group F)
    (hHullCut : π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l D x) =
      π '' pieceDomain l.group F z) :
    ∃ (k : ℕ) (f : Fin k → ClosedLoop Q) (I : ParabolicCuspClass (pieceGroup l.group F z) ↪ Fin k),
      (∀ i, (f i).Simple) ∧ Pairwise (fun i j => Disjoint (f i).trace (f j).trace) ∧
      frontier D = (⋃ i, (f i).trace) ∧
      (∃ B : Finset (Classes.Primitive l.group),
        frontier (π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l D x)) =
          (⋃ c ∈ B, Classes.trace l.group c) ∧
        ∃ q : ↥B ↪ Fin k, ∀ c,
          (primitiveLoop l.group (Classes.representative l.group c.val)).UnorientedFreelyHomotopic
            (f (q c))) ∧
      ∀ c, let a := promotePieceParabolic l.group F z hz
              (cuspClassPrimitive (pieceGroup l.group F z) c)
        ∃ (L : C(unitInterval, ℍ)) (g d : l.group) (n p : ℤ),
          (π ∘ L = (f (I c)).map) ∧ L 1 = (g : SL(2, ℝ)) • L 0 ∧
          g ≠ 1 ∧ |Matrix.trace (g : SL(2, ℝ)).val| = 2 ∧
          n ≠ 0 ∧ g ^ p = d * a.val ^ n * d⁻¹ := by
  classical
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace Q :=
    (OrbitSurface.isOpenQuotientMap_projection l.group).isQuotientMap.locallyPathConnectedSpace
  let : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp
    (hD.isConnected_iff_isPathConnected.mp hConn)
  let H := componentGroup l.group D x
  let G := originalDomainPSLGroup Γ l D x
  let C := CoreCover.coreDomain G
  let hH : H ≤ l.group := componentGroup_le l.group D x
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H l.group hH
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H l.group hH
  let : DiscreteTopology G := DiscreteTopology.of_subset
    (inferInstance : DiscreteTopology Γ) (originalDomainPSLGroup_le Γ l D x)
  let : IsCancelSMul G ℍ := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    intro y q h
    let e := Subgroup.inclusion (originalDomainPSLGroup_le Γ l D x)
    apply Subgroup.inclusion_injective (originalDomainPSLGroup_le Γ l D x)
    rw [map_one]
    exact IsCancelSMul.eq_one_of_smul (by exact h : e y • q = q)
  let g := originalDomainCoherentLift Γ l D x
  have hGP : ¬ IsCyclic G := by
    intro h
    let : IsCyclic G := h
    exact hNon (isCyclic_of_surjective g.equivalence.symm g.equivalence.symm.surjective)
  have hNear := actual_smooth_domain_preconnected_boundary_slices l.group D hSmooth
  have hFG := originalDomainPSLGroup_fg Γ l D x hD hx hK hNear
  obtain ⟨⟨o, ho⟩, hGeo, hArea, hFront⟩ := StrongFGCore.Classical.finitelyGenerated_core_geometry G g hFG hGP
  have hInv := FGCore.core_invariant G g
  have hClosed := CoreCover.coreDomain_closed G
  have hConv := CoreCover.coreDomain_convex G
  have hB := boundary_compact_of_projected_frontier H C hInv hClosed hFront
  have hP : IsCompact (frontier (imageDomain H C)) := (projected_frontier_eq H C hInv) ▸ hFront
  let r := (boundaryClasses H C hInv hClosed hGeo hB).card
  let eQ : (Fin r × LoopCircle) ≃ₜ WP.V5.Stage1.SubsurfaceCandidate.physicalBoundary H C :=
    actualCorePrimitiveCircleSystem H C hInv hClosed hGeo hB
  obtain ⟨k, f, hf, hd, hFrontD, ⟨q, hq⟩, hOld⟩ := actual_original_domain_old_parabolic_circle_catalogue
    l.group D x hD hx hK hSmooth C hInv hClosed hConv hGeo hNon hArea hP hB o ho r eQ
  let J := ParabolicCuspClass (pieceGroup l.group F z)
  let a (c : J) : primitiveParabolics l.group := promotePieceParabolic l.group F z hz
    (cuspClassPrimitive (pieceGroup l.group F z) c)
  have hLabel (c : J) : finiteCutCuspClassMap l.group F z hz c =
      (Quotient.mk (parabolicCuspSetoid l.group) (a c) : ParabolicCuspClass l.group) := by
    have hq : (Quotient.mk _ (cuspClassPrimitive (pieceGroup l.group F z) c) : J) = c :=
      Quotient.out_eq c
    exact (congrArg (finiteCutCuspClassMap l.group F z hz) hq).symm.trans rfl
  have ha : Function.Injective (fun c : J =>
      (Quotient.mk (parabolicCuspSetoid l.group) (a c) : ParabolicCuspClass l.group)) := by
    intro i j h
    apply finiteCutCuspClassMap_injective l.group F z hz
    rwa [hLabel, hLabel]
  let eH := Subgroup.inclusion hH
  have hEach (c : J) : ∃ i : Fin k,
      ∃ (L : C(unitInterval, ℍ)) (v d : l.group) (n p : ℤ),
        (π ∘ L = (f i).map) ∧ L 1 = (v : SL(2, ℝ)) • L 0 ∧
        v ≠ 1 ∧ |Matrix.trace (v : SL(2, ℝ)).val| = 2 ∧
        n ≠ 0 ∧ v ^ p = d * (a c).val ^ n * d⁻¹ := by
    obtain ⟨d, n, hn, hMem⟩ := actual_original_cut_cusp_power_in_hull_monodromy Γ l D x hFG hGP
      F z hz hHullCut (cuspClassPrimitive (pieceGroup l.group F z) c)
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    have hPower := actual_parabolic_zpow_nontrivial l.group (a c).val
      (a c).property.1 (a c).property.2.1 (n : ℤ) hn'
    let e := MulAut.conj d
    let b := e ((a c).val ^ (n : ℤ))
    have hB₀ : (b : SL(2, ℝ)) ∈ H := by
      simpa only [b, e, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv,
        zpow_natCast, Subgroup.coe_pow] using (show
          (d : SL(2, ℝ)) * ((a c).val : SL(2, ℝ)) ^ n * (d : SL(2, ℝ))⁻¹ ∈ H from hMem)
    let b₀ : H := ⟨b.val, hB₀⟩
    have hb : b ≠ 1 := fun h => hPower.1 (e.injective (h.trans (map_one e).symm))
    have hb₀ : b₀ ≠ 1 := fun h => hb (congrArg eH h)
    have hbTrace : |Matrix.trace (b : SL(2, ℝ)).val| = 2 := by
      let v : SL(2, ℝ) := ((a c).val ^ (n : ℤ) : l.group).val
      change |Matrix.trace ((d : SL(2, ℝ)) * v * (d : SL(2, ℝ))⁻¹).val| = 2
      rw [show (d : SL(2, ℝ)) * v * (d : SL(2, ℝ))⁻¹ =
        inFrame ((d : SL(2, ℝ))⁻¹) v by simp [inFrame], trace_inFrame]
      exact hPower.2
    obtain ⟨i, L, v, p, hL, hEnd, hp⟩ := hOld b₀ hb₀ hbTrace
    have hPow : (eH v) ^ p = b := by
      rw [← map_zpow, hp]
      rfl
    have hv := actual_parabolic_of_nontrivial_zpow l.group (eH v) p
      (hPow.symm ▸ hb) (hPow.symm ▸ hbTrace)
    exact ⟨i, L, eH v, d, n, p, hL, hEnd, hv.1, hv.2, hn', hPow⟩
  choose m hFound using hEach
  have hInject := original_cusp_to_old_frontier_index_injective l.group a ha f m
    (fun c => by
      obtain ⟨L, v, d, n, p, hL, hEnd, _, _, hn, he⟩ := hFound c
      exact ⟨L, v, d, n, p, hL, hEnd, hn, he⟩)
  have hSub (i : Fin k) : (f i).trace ⊆ frontier D := by
    rw [hFrontD]
    exact subset_iUnion (fun j => (f j).trace) i
  have hLoop (i : Fin r) :
      (postcompose (primitiveLoop H (Classes.representative H (actualCoreBoundaryClass H C
        hInv hClosed hGeo hB i))) (SubgroupLoops.inclusion H l.group hH)).UnorientedFreelyHomotopic
          (f (q i)) := by
    have hPrimitive := actualCorePrimitiveCircleSystem_loop H C hInv hClosed hGeo hB i
    change postcompose (WP.V5.Stage1.SubsurfaceCandidate.boundaryCircleLoop eQ i) (orbitInclusion H C) = _ at hPrimitive
    rw [← hPrimitive]
    exact hq i
  obtain ⟨B, hFrontB, _, j, hj⟩ :=
    actual_original_hull_frontier_indices_from_native_boundaries Γ l D x hInv hGeo hB hFG hGP
      (f ∘ q) (fun i => ⟨hf (q i), hSub (q i), hLoop i⟩)
      (fun _ _ h => hd (q.injective.ne h))
  rw [original_projected_axes_hull_eq Γ l D x] at hFrontB
  exact ⟨k, f, ⟨m, hInject⟩, hf, hd, hFrontD, ⟨B, hFrontB, j.trans q, hj⟩, hFound⟩

/-- A single original old-circle catalogue matches every cusp of the
actual closed marked hull to a distinct old peripheral loop. Its
correspondence remembers the original ambient parabolic class. -/
theorem actual_visible_hull_cusps_inject_into_old_frontier
    (D : Set Q) (x : ℍ) (hD : IsOpen D) (hx : π x ∈ D) (hConn : IsConnected D)
    (hK : IsCompact (closure D)) (hSmooth : HasNativeSmoothBoundary l.group D)
    (hNon : ¬ IsCyclic (componentGroup l.group D x))
    (F : Finset (Classes.Primitive l.group)) (z : ℍ) (hz : z ∈ cutOpen l.group F)
    (hHullCut : π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l D x) =
      π '' pieceDomain l.group F z) :
    ∃ (k : ℕ) (f : Fin k → ClosedLoop Q) (I : ParabolicCuspClass (pieceGroup l.group F z) ↪ Fin k),
      (∀ i, (f i).Simple) ∧ Pairwise (fun i j => Disjoint (f i).trace (f j).trace) ∧
      frontier D = (⋃ i, (f i).trace) ∧
      ∀ c, let a := promotePieceParabolic l.group F z hz
              (cuspClassPrimitive (pieceGroup l.group F z) c)
        ∃ (L : C(unitInterval, ℍ)) (g d : l.group) (n p : ℤ),
          (π ∘ L = (f (I c)).map) ∧ L 1 = (g : SL(2, ℝ)) • L 0 ∧
          g ≠ 1 ∧ |Matrix.trace (g : SL(2, ℝ)).val| = 2 ∧
          n ≠ 0 ∧ g ^ p = d * a.val ^ n * d⁻¹ := by
  obtain ⟨k, f, m, hf, hd, hFront, _, hCusp⟩ :=
    actual_visible_hull_joint_old_frontier Γ l D x hD hx hConn hK hSmooth hNon F z hz hHullCut
  exact ⟨k, f, m, hf, hd, hFront, hCusp⟩

end WP.V5.Stage1.DenseCuspZero
