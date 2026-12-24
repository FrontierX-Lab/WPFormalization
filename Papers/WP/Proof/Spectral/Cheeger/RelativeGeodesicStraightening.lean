import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCutData

/-! The geometric straightening statement (M.2) on the original cut. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z

/-- Both inequalities in (M.2) for an arbitrary finite smooth internal
interface in the original hyperbolic cut surface. -/
def FiniteCutStraightening : Prop :=
  ∀ (D : Set (Space Γ C)), SmoothInternalCut Γ C D →
    relativeCutLength Γ C D ≠ ⊤ →
      ∃ E, ∃ G : FiniteGeodesicPartition Δ hf F hs hd z hz E,
        G.length ≤ (relativeCutLength Γ C D).toReal ∧
          smallerSideArea Γ C D - (relativeCutLength Γ C D).toReal ≤ smallerSideArea Γ C E

end WP.Spectral.RelativeGeodesic
