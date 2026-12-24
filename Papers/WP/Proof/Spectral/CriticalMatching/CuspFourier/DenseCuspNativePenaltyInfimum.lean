import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspMarkedHullPerimeter
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspHullMarkedCut
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspFillComplement
import Papers.WP.Proof.Topology.ActualFiniteCutSameImageCusps

/-! The Appendix R comparison on the same complete quotient and actual
geodesic chambers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CyclicMetric
open WP.V5.Local.ConformalWitness.AnchoredHull

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- A connected geodesic region of the original quotient, with each actual
waist on one physical side of the chosen chamber. Rank zero gives the
whole quotient. A finite simple disjoint cut has stable intrinsic pieces. -/
structure NativePenaltyRegion where
  rank : ℕ
  waist : Fin rank → Classes.Primitive Δ
  injective : Function.Injective waist
  simple : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (waist i)).axis)
    (Ico 0 (Classes.length Δ (waist i)))
  disjoint : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (waist i)) (Classes.trace Δ (waist j))
  centre : Components Δ (orderedCut Δ waist)
  connectedSide : ∀ i, ∃! b : Fin 2, sideVertex Δ waist injective simple disjoint (i,b) = centre

namespace NativePenaltyRegion

variable {Δ}

def region (R : NativePenaltyRegion Δ) : Set (OrbitSurface Δ) :=
  closure (componentImage Δ (orderedCut Δ R.waist) R.centre)

def cusps (R : NativePenaltyRegion Δ) : ℕ :=
  Nat.card (ParabolicCuspClass (pieceGroup Δ (orderedCut Δ R.waist)
    (GlobalFactory.lift Δ (orderedCut Δ R.waist) R.centre)))

def ratio (R : NativePenaltyRegion Δ) (β : ℝ) : ℝ :=
  ((Measure.hausdorffMeasure 1 (frontier R.region) : ℝ≥0∞).toReal + β * R.cusps) /
    (OrbitSurface.area Δ R.region).toReal

end NativePenaltyRegion

/-- The penalized infimum over the actual connected geodesic competitors,
with the whole surface also displayed explicitly. -/
def nativeGeodesicPenaltyInfimum (β : ℝ) : ℝ :=
  sInf ({β * (Nat.card (ParabolicCuspClass Δ) : ℝ) / (OrbitSurface.area Δ univ).toReal} ∪
    range (fun R : NativePenaltyRegion Δ => R.ratio β))

private theorem nativePenaltyRange_nonneg (β : ℝ) (hβ : 0 ≤ β) (v : ℝ)
    (hv : v ∈ ({β * (Nat.card (ParabolicCuspClass Δ) : ℝ) / (OrbitSurface.area Δ univ).toReal} ∪
      range (fun R : NativePenaltyRegion Δ => R.ratio β))) : 0 ≤ v := by
  rcases hv with hv | ⟨R, rfl⟩
  · change v = _ at hv
    rw [hv]
    positivity
  · unfold NativePenaltyRegion.ratio
    positivity

theorem native_geodesic_penalty_infimum_nonneg (β : ℝ) (hβ : 0 ≤ β) :
    0 ≤ nativeGeodesicPenaltyInfimum Δ β := by
  unfold nativeGeodesicPenaltyInfimum
  exact le_csInf ⟨_, Or.inl rfl⟩ (fun v hv => nativePenaltyRange_nonneg Δ β hβ v hv)

theorem native_geodesic_penalty_infimum_le_region (β : ℝ) (hβ : 0 ≤ β)
    (R : NativePenaltyRegion Δ) : nativeGeodesicPenaltyInfimum Δ β ≤ R.ratio β :=
  csInf_le ⟨0, fun v hv => nativePenaltyRange_nonneg Δ β hβ v hv⟩ (Or.inr ⟨R, rfl⟩)

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
local instance nativePenaltyLiftDiscrete : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance nativePenaltyLiftFree : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l

local notation "Q" => OrbitSurface l.group
local notation "π" => OrbitSurface.projection l.group
local notation "P" => (Measure.hausdorffMeasure 1 : Measure Q)

/-- Construct the exact geodesic competitor and both estimates in the
proof of (R.2) on the same native quotient. -/
theorem actual_r2_domain_geodesic_competitor
    (β : ℝ) (hβ : 0 < β) (D : Set Q) (x : ℍ) (hx : π x ∈ D) (hD : IsOpen D)
    (hConn : IsConnected D) (hK : IsCompact (closure D))
    (hSmooth : HasNativeSmoothBoundary l.group D)
    (hCore : closure D ⊆ deepParabolicTruncation l.group (circumferenceDepth β))
    (hNon : ¬ IsCyclic (componentGroup l.group D x)) :
    ∃ R : NativePenaltyRegion l.group,
      OrbitSurface.area l.group D ≤ OrbitSurface.area l.group R.region + P (frontier D) ∧
      P (frontier R.region) + ENNReal.ofReal (β * (R.cusps : ℝ)) ≤ P (frontier D) := by
  classical
  let Y := π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l D x)
  obtain ⟨F, z, hz, hSimple, hDisjoint, hFront, hInt, hClosed, _, hArea⟩ :=
    actual_original_hull_is_closed_cut_piece Γ l D x hx hD hConn hK hSmooth hNon
  let c (i : Fin F.card) := F.equivFin.symm i
  let κ (i : Fin F.card) := (c i).val
  have hi : Function.Injective κ := Subtype.val_injective.comp F.equivFin.symm.injective
  have hs (i : Fin F.card) : InjOn (π ∘ (Classes.representative l.group (κ i)).axis)
      (Ico 0 (Classes.length l.group (κ i))) := hSimple _ (c i).property
  have hd (i j : Fin F.card) (h : i ≠ j) : Disjoint (Classes.trace l.group (κ i))
      (Classes.trace l.group (κ j)) := hDisjoint _ (c i).property _ (c j).property (hi.ne h)
  let F₀ := orderedCut l.group κ
  have hOrder : F₀ = F := by
    ext a
    constructor
    · rintro ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact (c i).property
    · intro ha
      obtain ⟨i, hi⟩ := F.equivFin.symm.surjective ⟨a, ha⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
  have hz₀ : z ∈ cutOpen l.group F₀ := hOrder.symm ▸ hz
  let v := factoryVertex l.group F₀ z hz₀
  have hImage : componentImage l.group F₀ v = ambientComponentImage l.group F z :=
    (factory_image_eq l.group F₀ z hz₀).symm.trans
      (congrArg (fun J => ambientComponentImage l.group J z) hOrder)
  have hInterior : interior Y = componentImage l.group F₀ v := hInt.trans hImage.symm
  have hClosure : closure (interior Y) = Y := by
    rw [hInt, RegionCompletion.closure_ambientComponentImage l.group F z hz hSimple hDisjoint]
    exact hClosed.symm
  have hFront₀ : frontier Y = cutTrace l.group F₀ := hOrder.symm ▸ hFront
  let R : NativePenaltyRegion l.group := ⟨F.card, κ, hi, hs, hd, v,
    original_regular_cut_piece_side_unique l.group κ hi hs hd v Y hInterior hClosure hFront₀⟩
  have hRegion : R.region = Y := (congrArg closure hInterior).symm.trans hClosure
  have hCusp : R.cusps = Nat.card (ParabolicCuspClass (pieceGroup l.group F z)) := by
    exact RegionCompletion.component_cusp_card_of_sameImage l.group F₀ F
      (GlobalFactory.lift l.group F₀ v) z (GlobalFactory.lift_mem l.group F₀ v) hImage
  refine ⟨R, ?_, ?_⟩
  · rw [hRegion]
    exact hArea
  · rw [hRegion, hCusp]
    exact actual_marked_hull_perimeter_with_cusps Γ l β hβ D x hD hx hConn hK hSmooth hCore hNon
      F z hz hClosed

end WP.V5.Stage1.DenseCuspZero
