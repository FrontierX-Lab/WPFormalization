import Papers.WP.Proof.Local.GenuineCutModuli.NativeChamberMarkedGenus
import Papers.WP.Proof.Local.GenuineCutModuli.ActualChamberMarkingEquiv

/-! The Euler number of the same realized open chamber is independent of its native model. -/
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

/-- The value is required to come from the original finite-cut Betti Euler number. -/
def realizedEuler (S : QuotientSurface.{u}) (M : Set S.Point) (χ : ℤ) : Prop :=
  ∃ (Δ : Subgroup SL(2, ℝ)) (_ : DiscreteTopology Δ) (_ : IsCancelSMul Δ ℍ)
    (K : Finset (Classes.Primitive Δ)) (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (hs : ∀ c ∈ K, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ K, ∀ d ∈ K, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ K),
    realizesChamber S M (pieceGroup Δ K z) ∧ finiteCutBettiEuler Δ hf K hs hd z hz = χ

theorem realizedEuler_unique (hc : S.domain = univ) {a b : ℤ}
    (L : realizedEuler S M a) (R : realizedEuler S M b) : a = b := by
  obtain ⟨Δ,h₁,h₂,K,hf,hs,hd,z,hz,hL,rfl⟩ := L
  obtain ⟨Λ,h₃,h₄,J,hf',hs',hd',w,hw,hR,rfl⟩ := R
  obtain ⟨H,e,he⟩ := actual_chamber_marking_equiv hc hL hR
  exact native_chamber_euler_eq_of_full_piece_marking Δ Λ K J hf hf' hs hd hs' hd' z hz w hw
    H e he

end WP.V5.GenuineChildCut
