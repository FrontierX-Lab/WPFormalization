import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckConductorPlot

/-! Compatibility at special points suffices for descent from the normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale

namespace Surface
namespace Realizable

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X Y : Scheme.{0}}

variable [IsReduced X] [IsNoetherian X] (q : X ⟶ k₀) [IsProper q]
  (hn : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
  {m : ℕ} (e : Fin (m + 1) ≃ IrreducibleComponent X)

local notation "N" => fun t => actualIntegralSchemeNormalization (actualReducedCurveComponent (e t))
local notation "π" => actualReducedCurveComponentNormalizationMap e
local notation "ν" j:max => Sigma.ι (N) j ≫ (π)
local notation "f₀" => Scheme.Hom.fromNormalization (actualGenericStalkCoproductMap X)
local notation "Z₀" => Scheme.Hom.normalization (actualGenericStalkCoproductMap X)
local notation "g₀" => actualNodalSingularι q
local notation "Σ₀" => actualNodalSingularScheme q
local notation "Ξ₀" => actualNodalNormalizedConductor q

open Filter _root_.Topology Brody
local notation "o" => IsLocalRing.closedPoint ℂ

variable {n : ℕ}

include hn hDim in
theorem conductor_glue_special (s : Fin n → Point X) (a : ∀ j, (N) j ⟶ Y)
    (ha : ∀ j k (p : Point ((N) j)) (r : Point ((N) k)),
      p ∈ originalNormalizedSpecialPoints q e s j → r ∈ originalNormalizedSpecialPoints q e s k →
      p ≫ (ν j) = r ≫ (ν k) → p ≫ a j = r ≫ a k) :
    ∃! b : X ⟶ Y, ∀ j, (ν j) ≫ b = a j := by
  apply conductor_glue q hn hDim e a
  intro j k p r hp hr he
  by_cases hx : (p ≫ (ν j)) (o) ∈ q.smoothLocus
  · obtain rfl := normalized_index q hn e p r hx he
    rw [normalized_inj q hn e p r hx he]
  exact ha j k p r ((special_iff q hn e s j p hp).mpr (fun h => hx h.1))
    ((special_iff q hn e s k r hr).mpr (fun h => hx (by rw [he]; exact h.1))) he

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
