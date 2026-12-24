import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReversalCandidates

/-! Mirror of a completed cut chamber, preserving each labelled end and its depth. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Metric Filter Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
namespace Holonomy.Goldman.Periods.Reflection

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.Topology PhysicalCuspLabels
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary
open RelativeHomeomorphGerm PlanarDiskCollarGerm
open WP.V5.Local.MarkedReference WP.V5.Local.BorderedSource WP.Topology.PlaneIsotopy
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap Filling.Developing.Mirror

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hΓ : OrbitSurface.area Γ univ ≠ ⊤) (d : ℝ) (hd : 0 < d) (hdF : d < fillCut)
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd₀ : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F) (hf : OrbitSurface.area Δ univ ≠ ⊤)

local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "K₀" => deepParabolicTruncation Γ d
local notation "M₀" => coreBoundary Γ d
local notation "K" => finiteCutCompactCore Δ F z hz
local notation "M" => markedCoreBoundary Δ F hs hd₀ z hz hf
local notation "J" => markedIndex Δ F z
local notation "A" => actualTargetCompactSet Δ F z hz
local notation "T" => actualTargetClosedCylinderEnds Δ F hs hd₀ z hz
local notation "S" => actualClosedCuspCylinders Γ d hd (hdF.trans_le fillCut_small)
local notation "π" => OrbitSurface.projection Γ
local notation "ρ" => OrbitSurface.projection D


open WP.Geometry.HyperbolicCusps.DepthTransport

include hΓ hd hdF in
theorem reversed_chamber {g n : ℕ}
    (P : PairModel K₀ M₀ g n) (Q : PairModel K M g n) (hv : 1 ≤ g ∨ 1 ≤ n) :
    ∃ (H : OrbitSurface D ≃ₜ OrbitSurface D) (a : PSL2) (x : ℍ),
      (∀ i, H '' (T).ends i = (T).ends i) ∧ (T).MapsRadius T id H ∧
      H '' imageDomain D C = imageDomain D C ∧ x ∈ cutComponent Δ F z ∧
      ∀ᶠ y in 𝓝 x, ρ (vertical (a • y)) = H (ρ y) := by
  obtain ⟨β,_,_⟩ := actual_compact_pair_comparison_neck_labels Δ F hs hd₀ z hz hf Γ hΓ d hd
    (hdF.trans_le fillCut_small) P Q
  obtain ⟨p,H,hp,hpT,_,hCore,hEnds,hRadius,hR⟩ :=
    exists_native_completed_reflected_reference_comparisons_preserve_radius Γ hΓ d hd hdF
      Δ F hs hd₀ z hz hf P Q hv β
  have hp0 : 0 ∈ p.source := hp.symm ▸ mem_ball_self zero_lt_one
  have hCenter : H false (p 0) ∈ _root_.interior A := by
    rw [← hCore false,← (H false).image_interior]
    exact mem_image_of_mem _ (hpT (p.map_source hp0))
  obtain ⟨B,a,x,i,hx,hEnd,hA,ha⟩ :=
    reversed_candidates D T p H _ hp0 hCenter hR
  let R := (H false).symm.trans B
  have hB (c) : B '' (S).ends c = (T).ends (β c) := by
    refine (Set.EqOn.image_eq ?_).trans (hEnds i c)
    intro y hy
    exact hEnd (β c) y ((hEnds i c) ▸ mem_image_of_mem _ hy)
  have hk (Y : Set (OrbitSurface D)) (Z : Set (OrbitSurface Γ))
      (h : H false '' Z = Y) (k : B '' Z = Y) : R '' Y = Y := by
    change (B ∘ (H false).symm) '' Y = Y
    have hi : (H false).symm '' Y = Z := by
      rw [← h,← image_comp,
        show (H false).symm ∘ H false = id from funext (H false).symm_apply_apply,
        image_id]
    rw [image_comp,hi,k]
  have he (j) : R '' (T).ends j = (T).ends j := by
    obtain ⟨c,rfl⟩ := β.surjective j
    exact hk _ _ (hEnds false c) (hB c)
  have hRad : (S).MapsRadius T β B := by
    intro c y
    obtain ⟨q,hq,hr⟩ := hRadius i c y
    refine ⟨q,?_,hr⟩
    rw [hEnd (β c) y.val (hq ▸ q.property),hq]
  refine ⟨R,a,x,he,?_,?_,?_,ha⟩
  · have hi := ClosedCylinderEnds.MapsRadius.symm S T β (H false) (hRadius false) (hEnds false)
    have hc := ClosedCylinderEnds.MapsRadius.comp T S T hi hRad
    rw [show β ∘ β.symm = id from funext β.apply_symm_apply] at hc
    exact hc
  · rw [native_closed_chamber_eq_compact_and_cusps Δ F hs hd₀ z hz, image_union,
      hk A K₀ (hCore false) (hA _ (hCore i))]
    simp only [image_iUnion, he]
  · rw [← pieceDomain_interior_eq_component Δ F z hz,
      ← preimage_interior D C (pieceDomain_invariant Δ F z)]
    exact interior_mono inter_subset_left hx

end Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
