import Papers.WP.Proof.Local.GenuineCutModuli.ActualChamberEulerUniqueness

/-! A native piece realizes the Betti Euler number in its actual ambient interior image. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

universe u
variable {S : QuotientSurface.{u}} {M : Set S.Point} {U V : Set ℍ}
    {D E : Subgroup SL(2, ℝ)} {F G : ℍ ≃ₜ ℍ}

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps PhysicalCuspLabels
open WP.V5.Local.MarkedReference
open scoped ENNReal

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (K : Finset (Classes.Primitive Δ)) (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (hs : ∀ c ∈ K, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ K, ∀ d ∈ K, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ K)

include hz in
theorem native_open_chamber_realization :
    realizesChamber (ActualSurface.quotientSurface Δ hf)
      (ambientComponentImage Δ K z) (pieceGroup Δ K z) := by
  refine ⟨Homeomorph.refl _,cutComponent Δ K z,cutComponent_open Δ K z,
    isConnected_connectedComponentIn_iff.mpr hz,rfl,?_,?_⟩
  · intro a
    obtain ⟨g,hg,he⟩ := Subgroup.mem_map.mp a.property
    refine ⟨PrimitiveAxisBridge.deckEquiv Δ g,?_,?_⟩
    · intro x hx
      have h : (fun y : ℍ => g • y) '' cutComponent Δ K z = cutComponent Δ K z := hg
      exact h ▸ mem_image_of_mem _ hx
    · intro x
      change (a : SL(2, ℝ)) • x = (g : SL(2, ℝ)) • x
      rw [← he]
      rfl
  · intro x hx y hy he
    exact (OrbitSurface.projection_eq_iff _ _ _).mp
      ((component_projection_eq_iff Δ K z x y hx hy).mpr he)

open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory
open OriginalBD IntrinsicBoundary RegionCompletion

theorem native_chamber_realized_euler (v : Components Δ K) :
    let Q := piece Δ K hf hs hd v
    realizedEuler (ActualSurface.quotientSurface Δ hf) (Q.point '' intrinsicInterior Q.model)
      (2 - 2 * (Q.model.genus : ℤ) - Q.model.cusps - Q.model.boundaries) := by
  let w := GlobalFactory.lift Δ K v
  have hw := lift_mem Δ K v
  intro Q
  refine ⟨Δ,inferInstance,inferInstance,K,hf,hs,hd,w,hw,?_,?_⟩
  · change realizesChamber (ActualSurface.quotientSurface Δ hf) (closedPieceAmbientMap Δ K w ''
      intrinsicInterior (borderedGeometry Δ K w hw hf hs hd)) _
    rw [ambient_image_interior]
    exact native_open_chamber_realization Δ K hf w hw
  · exact OriginalBD.geometricGenus_euler Δ K w hw hf hs hd

end WP.V5.GenuineChildCut
