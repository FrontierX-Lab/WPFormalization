import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReversalChamber

/-! Affine circle normalization preserves the reversed germ and the deep cusp radii. -/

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

local notation "X" => Space D C
local notation "B" => ConnectedComponents (boundary D C)
local notation "ell" => physicalPeriod Δ F hs hd₀ z hz
local notation "χ" => (fun k : B => fun t : AddCircle (ell k) =>
  (physicalCircle Δ F hs hd₀ z hz k t).val.val)

include hΓ hd hdF in
theorem reversed_angle {g n : ℕ}
    (P : PairModel K₀ M₀ g n) (Q : PairModel K M g n) (hv : 1 ≤ g ∨ 1 ≤ n) :
    ∃ (f : X ≃ₜ X) (s : B → ℤ) (a : PSL2) (x : ℍ),
      x ∈ cutComponent Δ F z ∧
      (∀ᶠ y in 𝓝 x, ∃ hy : y ∈ C,
        ρ (vertical (a • y)) = (f (restrictedProjection D C ⟨y,hy⟩)).val) ∧
      (∀ c : ParabolicCuspClass D, ∃ R : ℝ, ∀ p : (T).ends (.inr c),
        R ≤ (((T).chart (.inr c)) p).1.val →
        ∃ (hp : p.val ∈ imageDomain D C) (q : (T).ends (.inr c)),
          q.val = (f ⟨p.val,hp⟩).val ∧
            (((T).chart (.inr c)) q).1 = (((T).chart (.inr c)) p).1) ∧
      (∀ k, s k = 1 ∨ s k = -1) ∧
      ∀ (k : B) (t : AddCircle (ell k)), f (χ k t) =
        χ k (AddCircle.homeomorphAddCircle (ell k) (ell k)
          (physicalPeriod_pos Δ F hs hd₀ z hz k).ne'
          (physicalPeriod_pos Δ F hs hd₀ z hz k).ne' (s k • t)) := by
  obtain ⟨H,a,x,hEnds,hRadius,hBody,hx,hGerm⟩ :=
    reversed_chamber Γ hΓ d hd hdF Δ F hs hd₀ z hz hf P Q hv
  have hSub (p : OrbitSurface D) : p ∈ imageDomain D C ↔ H p ∈ imageDomain D C := by
    exact H.injective.mem_set_image.symm.trans (congrArg (H p ∈ ·) hBody).to_iff
  let f := H.subtype hSub
  have hMatch (k : B) : f '' range (χ k) = range (χ k) := by
    rw [← native_outward_funnel_attach_eq_physical_circle Δ F hs hd₀ z hz hf]
    have hE (p : X) : p.val ∈ (T).ends (.inl k) ↔
        (f p).val ∈ (T).ends (.inl k) := by
      change p.val ∈ (T).ends (.inl k) ↔ H p.val ∈ (T).ends (.inl k)
      exact H.injective.mem_set_image.symm.trans
        (congrArg (H p.val ∈ ·) (hEnds (.inl k))).to_iff
    change f '' {p : X | p.val ∈ (T).ends (.inl k)} =
      {p : X | p.val ∈ (T).ends (.inl k)}
    conv_lhs =>
      rw [show {p : X | p.val ∈ (T).ends (.inl k)} =
        f ⁻¹' {p : X | p.val ∈ (T).ends (.inl k)} from Set.ext hE, f.image_preimage]
  obtain ⟨f',s,V,W,hs',hV,hVx,hAgree,hW,hWFix,hAngle⟩ :=
    exists_native_chamber_angular_comparison_with_compact_support
    Δ F hs hd₀ z hz f (fun k => ell k) (fun k => physicalPeriod_pos Δ F hs hd₀ z hz k)
    (fun k => χ k) (fun k => native_physical_boundary_circle_isClosedEmbedding Δ F hs hd₀ z hz k)
    hMatch x hx
  refine ⟨f',s,a,x,hx,?_,?_,hs',hAngle⟩
  · obtain ⟨O,hO,hOV⟩ := isOpen_induced_iff.mp hV
    have hxO : ρ x ∈ O := by
      let p : X := ⟨ρ x,⟨x,subset_closure hx,rfl⟩⟩
      change p ∈ Subtype.val ⁻¹' O
      rw [hOV]
      exact hVx
    filter_upwards [hGerm,(cutComponent_open Δ F z).mem_nhds hx,
      (hO.preimage (OrbitSurface.continuous_projection D)).mem_nhds hxO] with y hyA hy hyO
    let p : X := ⟨ρ y,⟨y,subset_closure hy,rfl⟩⟩
    have hpV : p ∈ V := hOV ▸ show p ∈ Subtype.val ⁻¹' O from hyO
    refine ⟨subset_closure hy,?_⟩
    change ρ (vertical (a • y)) = (f' p).val
    rw [hAgree hpV]
    exact hyA
  · intro c
    obtain ⟨R,hR⟩ := (T).eventually_avoids_compact (.inr c) (Subtype.val '' W)
      (hW.image continuous_subtype_val)
    refine ⟨R,fun p hp => ?_⟩
    have hPC : p.val ∈ imageDomain D C := by
      apply interior_subset
      have hmono := classRegion_mono D (finiteCutCoreDepth Δ F z hz)
        (finiteCutDepthSupport Δ F z hz) (finiteCutDepthSupport_bounds Δ F z hz).2.1.le c
      exact (closure_mono hmono).trans ((finiteCut_depth_support_inside Δ F z hz c).trans
        (componentOrbitImage_eq_domain_interior Δ F z hz).subset) p.property
    obtain ⟨q,hq,hr⟩ := hRadius (.inr c) p
    refine ⟨hPC,q,?_,hr⟩
    have hpW : (⟨p.val,hPC⟩ : X) ∈ Wᶜ := fun h => hR p hp ⟨_,h,rfl⟩
    rw [hWFix hpW]
    exact hq

end Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
