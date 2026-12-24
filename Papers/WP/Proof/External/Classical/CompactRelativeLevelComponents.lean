import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCutData
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothLevels

/-! Regular preimage and compact one-manifold classification, specialized to
the actual quotient charts of a smooth cut surface. This ordinary differential
topology does not estimate lengths or areas. -/

noncomputable section
set_option autoImplicit false

namespace WP.External.Classical

open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge FiniteCut
open WP.External.ShortLoopStraighteningGeometry WP.Spectral.RelativeGeodesic
open WP.V5.Task2.CriticalMoving

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "Y" => pieceDomain Δ F z
local notation "X" => Space Γ Y

/-- A compact regular preimage on the closed actual piece consists of
finitely many disjoint smooth circles and transverse compact arcs. The
regular preimage theorem with boundary is Milnor, *Topology from the
Differentiable Viewpoint*, §2, Lemma 4, pp. 13–14. The compact connected
one-manifold classification is the appendix, pp. 55–56. The actual
geodesic boundary has the local half-plane germ from
`pieceDomain_full_halfplane_germ`. -/
def CompactRegularRelativeLevelComponents : Prop :=
  ∀ (u : X → ℝ) (φ : ℂ → ℝ) (r : ℝ),
    ContDiffOn ℝ (⊤ : ℕ∞) φ ActualPDE.upperHalfPlaneSet →
    (∀ w : ℍ, w ∈ Y →
      φ (w : ℂ) = u ((finiteCutQuotientSurface Δ hf F hs hd z hz).project w)) →
    RegularRelativeLevel Y φ r →
    IsCompact {x : X | u x = r} →
    ∃ (n m : ℕ) (f : Fin n → ClosedLoop X) (a : Fin m → C(unitInterval, X)),
      (∀ i, (f i).Simple ∧ smoothClosedLoop Γ Y (f i) ∧
        (f i).trace ⊆ relativeInterior Γ Y) ∧
      (∀ j, smoothProperArc Γ Y (a j)) ∧
      Pairwise (fun i j => Disjoint (f i).trace (f j).trace) ∧
      Pairwise (fun i j => Disjoint (range (a i)) (range (a j))) ∧
      (∀ i j, Disjoint (f i).trace (range (a j))) ∧
      {x : X | u x = r} = (⋃ i, (f i).trace) ∪ ⋃ j, range (a j)

end WP.External.Classical
