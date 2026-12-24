import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReversalAngle

/-! Lift of each reversed closed chamber preserving its actual side components. -/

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
theorem reversed_lift {g n : ℕ}
    (P : PairModel K₀ M₀ g n) (Q : PairModel K M g n) (hv : 1 ≤ g ∨ 1 ≤ n) :
    ∃ (f : X ≃ₜ X) (G : ℍ ≃ₜ ℍ) (E : D ≃* D) (s : B → ℤ)
      (a : PSL2) (x : ℍ),
      IsotopicToIdentity (G.trans vertical) ∧ x ∈ cutComponent Δ F z ∧
      (∀ᶠ y in 𝓝 x, G y = vertical (a • y)) ∧
      MapsTo G (cutComponent Δ F z) (cutComponent Δ F z) ∧
      (∀ p : C, ρ (G p.val) = (f (restrictedProjection D C p)).val) ∧
      (∀ (b : D) y, G (b • y) = E b • G y) ∧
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
  obtain ⟨f,s,a,x,hx,hg,hc,hs',hAngle⟩ :=
    reversed_angle Γ hΓ d hd hdF Δ F hs hd₀ z hz hf P Q hv
  let e (k : B) := AddCircle.homeomorphAddCircle (ell k) (ell k)
    (physicalPeriod_pos Δ F hs hd₀ z hz k).ne' (physicalPeriod_pos Δ F hs hd₀ z hz k).ne'
  have hMatch (k : B) : f '' range (χ k) = range (χ k) := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨e k (s k • t),(hAngle k t).symm⟩
    · rintro _ ⟨t,rfl⟩
      obtain ⟨v,rfl⟩ := (e k).surjective t
      have hS : Involutive (fun p : AddCircle (ell k) => s k • p) := by
        rcases hs' k with h | h <;> intro p <;> simp [h]
      have hSv : s k • (s k • v) = v := hS v
      exact ⟨χ k (s k • v),⟨_,rfl⟩,by rw [hAngle,hSv]⟩
  obtain ⟨H,hCore,_,hBody⟩ := native_completed_chambers_homeomorph_of_closed_cuffs
    Δ F hs hd₀ z hz hf Δ F hs hd₀ z hz hf (Equiv.refl _) f hMatch
  have hLocal : ∀ᶠ y in 𝓝 x, ρ (vertical (a • y)) = H (ρ y) := by
    filter_upwards [hg] with y hy
    obtain ⟨hy,hp⟩ := hy
    exact hp.trans (hCore (restrictedProjection D C ⟨y,hy⟩)).symm
  obtain ⟨G,E,hIso,hgerm,hProj,hDeck⟩ := mirror_lift_of_germ D D H a x hLocal
  refine ⟨f,G,E,s,a,x,hIso,hx,hgerm,?_,?_,hDeck,hc,hs',hAngle⟩
  · intro y hy
    have hy' : ρ y ∈ _root_.interior (imageDomain D C) := by
      change y ∈ ρ ⁻¹' _root_.interior (imageDomain D C)
      rw [preimage_interior D C (pieceDomain_invariant Δ F z),
        pieceDomain_interior_eq_component Δ F z hz]
      exact hy
    have hG : ρ (G y) ∈ _root_.interior (imageDomain D C) := by
      rw [hProj,← hBody,← H.image_interior]
      exact mem_image_of_mem _ hy'
    rw [← pieceDomain_interior_eq_component Δ F z hz,
      ← preimage_interior D C (pieceDomain_invariant Δ F z)]
    exact hG
  · intro p
    rw [hProj,show ρ p.val = (restrictedProjection D C p).val from rfl,hCore]

end Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
