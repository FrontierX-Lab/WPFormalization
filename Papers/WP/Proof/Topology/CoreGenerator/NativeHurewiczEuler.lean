import Papers.WP.Proof.Topology.CoreGenerator.NativeEuler
import Papers.WP.Proof.Topology.CoreGenerator.RationalGeneratorBound
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CoreGenerator
open Set CategoryTheory WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open FiniteCut FiniteCut.OriginalBD FiniteCut.CWCount WP.Topology

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
  (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "B" => borderedGeometry Δ F z hz hf hs hd

/-- The SAME actual bordered surface has negative Euler at most the
number of its genuine based-loop generators. Actual path connectivity and
actual generators remain normal explicit mathematical inputs; no SF model,
network budget or desired carrier estimate is supplied by the classic. -/
theorem native_generator_bound
    [PathConnectedSpace (B).surface.Point] (x : (B).surface.Point)
    (s : Finset (FundamentalGroup (B).surface.Point x))
    (hsgen : Subgroup.closure (s : Set (FundamentalGroup (B).surface.Point x)) = ⊤) :
    (B).negativeEuler ≤ s.card :=
  (native_negativeEuler_le_firstBetti Δ F z hz hf hs hd).trans
    (rational_first_betti_finite_and_bound (B).surface.Point x s hsgen).2

/-- On a connected actual finite-cut piece, the zeroth Betti number is one.
The resulting generator bound retains that unit in the Euler formula. In
particular two genuine generators give negative Euler characteristic at
most one. -/
theorem native_negativeEuler_add_one_le_generators
    [PathConnectedSpace (B).surface.Point] (x : (B).surface.Point)
    (s : Finset (FundamentalGroup (B).surface.Point x))
    (hsgen : Subgroup.closure (s : Set (FundamentalGroup (B).surface.Point x)) = ⊤) :
    (B).negativeEuler + 1 ≤ s.card := by
  let h₀Iso : RationalHomology.group (B).surface.Point 0 ≅ ModuleCat.of ℚ ℚ :=
    asIso ((TopCat.of (B).surface.Point).singularHomology₀ε (ModuleCat.of ℚ ℚ))
  have h₀ : Module.finrank ℚ (RationalHomology.group (B).surface.Point 0) = 1 := by
    rw [h₀Iso.toLinearEquiv.finrank_eq]
    exact Module.finrank_self ℚ
  have h := oldChi_eq_rawBetti Δ F z hz hf hs hd
  rw [oldChi_eq_negativeEuler Δ F z hz hf hs hd] at h
  change -((B).negativeEuler : ℤ) =
    (Module.finrank ℚ (RationalHomology.group (B).surface.Point 0) : ℤ) -
      Module.finrank ℚ (RationalHomology.group (B).surface.Point 1) +
      Module.finrank ℚ (RationalHomology.group (B).surface.Point 2) at h
  have h₁ := (rational_first_betti_finite_and_bound (B).surface.Point x s hsgen).2
  rw [h₀] at h
  omega

end WP.V5.Stage1.CoreGenerator
