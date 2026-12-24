import Papers.WP.Proof.Local.MarkedReference.ActualTargetClosedEnds
import Papers.WP.Proof.Geometry.HyperbolicFreeConjugacy
import Papers.WP.Proof.Geometry.HyperbolicLoopStraightening
import Papers.WP.Proof.Geometry.ParabolicCuspConjugacy
import Papers.WP.Proof.Topology.Annulus.ClosedLoopClasses

/-! The complete target cylinders factor through their actual cyclic
covers. Primitive lifted endpoints in them retain the same deck class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.MarkedReference

open WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open PrimitiveAxisBridge FiniteCut PhysicalCuspLabels
open WP.V5.Stage1.MarkedQuotientTransport (imageProjection)

variable (G : Subgroup SL(2, ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]

/-- Any ambient lift of a loop admitting a lift to the true cyclic
quotient has an endpoint conjugate to a genuine power of its generator. -/
theorem cyclic_quotient_loop_deck_conjugate_power
    (d : G) (f : ClosedLoop (OrbitSurface G)) (F : C(unitInterval, ℍ))
    (hF : OrbitSurface.projection G ∘ F = f.map) (a : G)
    (ha : F 1 = (a : SL(2, ℝ)) • F 0)
    (h : ClosedLoop (OrbitSurface (Subgroup.zpowers (d : SL(2, ℝ)))))
    (hh : ∀ t, cuspInclusion G d (h.map t) = f.map t) :
    ∃ (b : G) (n : ℤ), a = b * d ^ n * b⁻¹ := by
  let K := Subgroup.zpowers (d : SL(2, ℝ))
  have hK : K ≤ G := Subgroup.zpowers_le.mpr d.property
  letI : DiscreteTopology K := SubgroupLoops.discrete_of_le K G hK
  letI : IsCancelSMul K ℍ := SubgroupLoops.free_of_le K G hK
  obtain ⟨q,k,hq,hqEnd⟩ := exists_deck_lift K h
  have hGq : OrbitSurface.projection G ∘ q = f.map := by
    funext t
    change OrbitSurface.projection G (q t) = f.map t
    rw [← cuspInclusion_projection G d,show OrbitSurface.projection K (q t) = h.map t from
      congrFun hq t]
    exact hh t
  let k' : G := ⟨k,hK k.property⟩
  have hqEnd' : q 1 = (k' : SL(2, ℝ)) • q 0 := hqEnd
  obtain ⟨b,hb⟩ := conjugate_of_freelyHomotopic G f f
    ⟨ContinuousMap.HomotopyWith.refl _ f.closed⟩ q F hGq hF k' a hqEnd' ha
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp k.property
  have hk : k' = d ^ n := Subtype.ext hn.symm
  exact ⟨b,n,hb.trans (by rw [hk])⟩

/-- An ambient lift of a primitive meridian in a cylindrical component
represents precisely its original generator, up to conjugacy and reversal. -/
theorem primitive_cyclic_quotient_loop_deck_conjugacy
    (d : G) (a : G) (ha : a ≠ 1) (hPrim : ∀ b : G, ∀ k : ℕ, 2 ≤ k → b ^ k ≠ a)
    (f : ClosedLoop (OrbitSurface G)) (F : C(unitInterval, ℍ))
    (hF : OrbitSurface.projection G ∘ F = f.map)
    (hEnd : F 1 = (a : SL(2, ℝ)) • F 0)
    (h : ClosedLoop (OrbitSurface (Subgroup.zpowers (d : SL(2, ℝ)))))
    (hh : ∀ t, cuspInclusion G d (h.map t) = f.map t) :
    ∃ b : G, a = b * d * b⁻¹ ∨ a = b * d⁻¹ * b⁻¹ := by
  obtain ⟨b,n,hn⟩ := cyclic_quotient_loop_deck_conjugate_power G d f F hF a hEnd h hh
  have hConj : a = (b * d * b⁻¹) ^ n := hn.trans (map_zpow (MulAut.conj b) d n)
  rcases primitive_zpow_exponent (b * d * b⁻¹) a ha hPrim n hConj with he | he
  · exact ⟨b,Or.inl (by simpa only [he,zpow_one] using hn)⟩
  · exact ⟨b,Or.inr (by simpa only [he,zpow_neg_one] using hn)⟩

/-- The exact closed cusp embeds into its original parabolic cyclic
quotient over the inclusion into the complete surface. -/
theorem actual_closed_cusp_factors_cyclic
    (e : ℝ) (he : 0 < e) (heq : e < 1 / 4) (c : ParabolicCuspClass G) :
    ∃ L : C(closure (cuspClassRegionAt G e c),
        OrbitSurface (Subgroup.zpowers ((cuspClassPrimitive G c).val : SL(2, ℝ)))),
      ∀ p, cuspInclusion G (cuspClassPrimitive G c).val (L p) = p.val := by
  let d := (cuspClassPrimitive G c).val
  let P := cuspClassFrame G c
  let q := cuspClassShift G c
  let hq := cuspClassFrame_form G c
  let E := parabolicQuotientHomeomorph P d q hq
  let A := Homeomorph.setCongr (congrArg closure (cuspClassRegionAt_representative G e c))
  let T := actualClosedTailHomeomorph G d (cuspClassPrimitive G c).property
    P q hq (cuspClassShift_ne_zero G c) e he heq
  let Z := A.trans T.symm
  let L : C(closure (cuspClassRegionAt G e c),
      OrbitSurface (Subgroup.zpowers (d : SL(2, ℝ)))) :=
    ⟨fun p => E.symm ((Z p).1,(Z p).2.val), E.symm.continuous.comp
      (Z.continuous.fst.prodMk (continuous_subtype_val.comp Z.continuous.snd))⟩
  refine ⟨L,fun p => ?_⟩
  calc
    cuspInclusion G d (L p) = (T (Z p)).val := rfl
    _ = (A p).val := congrArg Subtype.val (T.apply_symm_apply (A p))
    _ = p.val := rfl

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "A" => markedBoundaryPrimitiveAxis Δ F hs hd z hz
local notation "W" => markedTargetFunnelWall Δ F hs hd z hz
local notation "hZ" => component_subset_interior_domain Δ F z (mem_cutComponent Δ F z hz)

/-- Both kinds of complete original target end factor through the cyclic
quotient generated by their own original primitive matrix. -/
theorem actual_target_closed_end_factors_cyclic (i : markedIndex Δ F z) :
    let d := markedEndDeck Δ F hs hd z hz i
    ∃ L : C(actualTargetClosedEndSets Δ F hs hd z hz i,
        OrbitSurface (Subgroup.zpowers (d : SL(2, ℝ)))),
      ∀ p, cuspInclusion D d (L p) = p.val := by
  cases i with
  | inr c =>
    exact actual_closed_cusp_factors_cyclic D (finiteCutCoreDepth Δ F z hz)
      (finiteCutCoreDepth_pos Δ F z hz) (finiteCutCoreDepth_lt_quarter Δ F z hz) c
  | inl j =>
    let d : D := (deckEquiv D).symm ((A j).deck)
    let K := Subgroup.zpowers (d : SL(2, ℝ))
    let U := closure (wallOutside C z hZ (W j))
    obtain ⟨E,hE⟩ := actual_closed_wallOutside_quotient_homeomorph C z hZ D
      (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
      (pieceDomain_geodesicallyConvex Δ F z) (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
      (W j) (A j) rfl
    refine ⟨⟨fun p => (E.symm p).val,continuous_subtype_val.comp E.symm.continuous⟩,?_⟩
    intro p
    obtain ⟨x,hx,hq⟩ := (E.symm p).property
    have hp : (imageProjection (OrbitSurface.projection K) U ⟨x,hx⟩) = E.symm p :=
      Subtype.ext hq
    calc
      cuspInclusion D d (E.symm p).val = OrbitSurface.projection D x :=
        (congrArg (cuspInclusion D d) hq).symm
      _ = (E (imageProjection (OrbitSurface.projection K) U ⟨x,hx⟩)).val := (hE ⟨x,hx⟩).symm
      _ = p.val := by rw [hp,E.apply_symm_apply]

end WP.V5.Local.MarkedReference
