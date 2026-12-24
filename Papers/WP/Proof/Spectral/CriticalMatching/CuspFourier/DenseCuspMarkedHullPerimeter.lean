import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspVisibleHullCuspInjection
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspOldFrontierJointCharge

/-! The exact R.2 perimeter penalty on the same original closed hull and
its actual intrinsic cusps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FreeLoops FiniteCut
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CyclicMetric
open WP.V5.Local.ConformalWitness.AnchoredHull
open WP.External.ShortLoopStraighteningGeometry

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
local instance markedHullPerimeterDiscrete : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance markedHullPerimeterFree : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l

local notation "Q" => OrbitSurface l.group
local notation "π" => OrbitSurface.projection l.group
local notation "P" => (Measure.hausdorffMeasure 1 : Measure Q)

/-- Exactly the physical perimeter plus one `β` per original cusp of the
actual hull cut piece is bounded by the old smooth perimeter. -/
theorem actual_marked_hull_perimeter_with_cusps
    (β : ℝ) (hβ : 0 < β) (D : Set Q) (x : ℍ) (hD : IsOpen D)
    (hx : π x ∈ D) (hConn : IsConnected D) (hK : IsCompact (closure D))
    (hSmooth : HasNativeSmoothBoundary l.group D)
    (hCore : closure D ⊆ deepParabolicTruncation l.group (circumferenceDepth β))
    (hNon : ¬ IsCyclic (componentGroup l.group D x))
    (F : Finset (Classes.Primitive l.group)) (z : ℍ) (hz : z ∈ cutOpen l.group F)
    (hHullCut : π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l D x) =
      π '' pieceDomain l.group F z) :
    let Y := π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l D x)
    P (frontier Y) + ENNReal.ofReal
        (β * (Nat.card (ParabolicCuspClass (pieceGroup l.group F z)) : ℝ)) ≤ P (frontier D) := by
  classical
  let Y := π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l D x)
  obtain ⟨k, f, j, hf, hDisj, hFrontD, ⟨B, hFrontY, i, hi⟩, hj⟩ :=
    actual_visible_hull_joint_old_frontier Γ l D x hD hx hConn hK hSmooth hNon F z hz hHullCut
  let J := ParabolicCuspClass (pieceGroup l.group F z)
  let : Finite J := Finite.of_injective j j.injective
  let : Fintype J := Fintype.ofFinite J
  let e : Fin (Nat.card J) ≃ J := (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm
  let c (a : Fin B.card) := B.equivFin.symm a
  let κ (a : Fin B.card) := (c a).val
  let i₀ : Fin B.card ↪ Fin k := B.equivFin.symm.toEmbedding.trans i
  let j₀ : Fin (Nat.card J) ↪ Fin k := e.toEmbedding.trans j
  have hGeo (a : Fin B.card) :
      (primitiveLoop l.group (Classes.representative l.group (κ a))).UnorientedFreelyHomotopic
        (f (i₀ a)) := hi (c a)
  have hPar (b : Fin (Nat.card J)) : ∃ (L : C(unitInterval, ℍ)) (g : l.group),
      π ∘ L = (f (j₀ b)).map ∧ L 1 = (g : SL(2, ℝ)) • L 0 ∧
      g ≠ 1 ∧ |Matrix.trace (g : SL(2, ℝ)).val| = 2 := by
    obtain ⟨L, g, _, _, _, hL, hE, hNon, hTrace, _⟩ := hj (e b)
    exact ⟨L, g, hL, hE, hNon, hTrace⟩
  have hPenalty := original_core_perimeter_of_joint_old_frontier l.group β hβ D hCore
    κ f hf hFrontD hDisj i₀ j₀ hGeo hPar
  have hY : frontier Y = ⋃ a, Classes.trace l.group (κ a) := by
    rw [hFrontY]
    ext p
    constructor
    · intro hp
      obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.mp hp
      exact mem_iUnion.mpr ⟨B.equivFin ⟨a, ha⟩, by simpa only [κ, c, Equiv.symm_apply_apply] using hpa⟩
    · intro hp
      obtain ⟨a, hpa⟩ := mem_iUnion.mp hp
      exact mem_iUnion₂.mpr ⟨κ a, (c a).property, hpa⟩
  have hSimple (a : Fin B.card) :
      InjOn (π ∘ (Classes.representative l.group (κ a)).axis)
        (Ico 0 (Classes.length l.group (κ a))) :=
    primitiveClass_simple_representative l.group (κ a) _ (hf (i₀ a)) (hGeo a)
  have hDisjoint : Pairwise (fun a b : Fin B.card =>
      Disjoint (Classes.trace l.group (κ a)) (Classes.trace l.group (κ b))) := by
    intro a b hab
    have hne : κ a ≠ κ b := (Subtype.val_injective.comp B.equivFin.symm.injective).ne hab
    exact primitiveClass_traces_disjoint_of_ne l.group (κ a) (κ b) hne _ _ (hf (i₀ a))
      (hf (i₀ b)) (hGeo a) (hGeo b) (hDisj (i₀.injective.ne hab))
  have hMeas (a : Fin B.card) : MeasurableSet (Classes.trace l.group (κ a)) := by
    rw [FiniteCut.trace_eq_projection_fundamentalSegment]
    exact ((FiniteCut.fundamentalSegment_compact l.group (κ a)).image
      (OrbitSurface.continuous_projection l.group)).measurableSet
  have hLength : P (frontier Y) = ENNReal.ofReal (∑ a, Classes.length l.group (κ a)) := by
    rw [hY, measure_iUnion hDisjoint hMeas, tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg (fun a _ => (Classes.length_pos _ _).le)]
    exact Finset.sum_congr rfl (fun a _ => simple_primitive_waist_h1_eq_length _ _ (hSimple a))
  change P (frontier Y) + ENNReal.ofReal (β * (Nat.card J : ℝ)) ≤ _
  rw [hLength, ← ENNReal.ofReal_add (Finset.sum_nonneg fun a _ => (Classes.length_pos _ _).le)
    (mul_nonneg hβ.le (Nat.cast_nonneg _))]
  exact hPenalty

end WP.V5.Stage1.DenseCuspZero
