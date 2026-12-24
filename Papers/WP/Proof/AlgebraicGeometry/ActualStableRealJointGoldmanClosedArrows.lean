import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedPhysical

/-! Extend the chamber primitives to the deck action groupoid. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise

namespace Shore
variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
open WP.V5.Local.MarkedReference
local notation "Word" => Deck R.val
variable (f : Deck R.val → Deck R.val → ℝ)
  (hf : ∀ a b c, barBoundary f a b c = 0)


variable {g : ℕ} {D : ReferencePants R P g} {j : Fin (WP.dimension g n)}

theorem chamber_selector :
    ∃ t : Set ℍ → Word, ∀ (a : Word) (U : Set ℍ), t (a • U) • a • U = t U • U := by
  classical
  let O (U : Set ℍ) := Set.range (fun d : Word => d • U)
  have h (U : Set ℍ) : (O U).Nonempty := ⟨_,1,rfl⟩
  let Q (S : Set (Set ℍ)) := if hS : S.Nonempty then hS.some else ∅
  have he (U : Set ℍ) : ∃ d : Word, d • U = Q (O U) := by
    change Q (O U) ∈ O U
    dsimp only [Q]
    rw [dite_eq_left (h U)]
    exact (h U).some_mem
  choose t ht using he
  refine ⟨t,fun a U => ?_⟩
  have ho : O (a • U) = O U := by
    ext V
    constructor
    · rintro ⟨d,rfl⟩
      exact ⟨d * a,mul_smul d a U⟩
    rintro ⟨d,rfl⟩
    exact ⟨d * a⁻¹,by simp only [mul_smul,inv_smul_smul]⟩
  rw [ht,ht,ho]

include hf in
theorem chamber_arrows (Z : Set ℍ → Word → ℝ) :
    ∃ q : Set ℍ → Word → ℝ,
      (∀ (U : Set ℍ) (a : Word), Regional f U Z → a • U = U → q U a = Z U a) ∧
      ∀ (U : Set ℍ), (∀ d : Word, Regional f (d • U) Z) →
        ∀ a b : Word, f a b = q U b - q U (a*b) + q (b • U) a := by
  obtain ⟨t,ht⟩ := chamber_selector (R := R)
  let m (U : Set ℍ) (a : Word) := t (a • U) * a * (t U)⁻¹
  let q (U : Set ℍ) (a : Word) :=
    Z (t U • U) (m U a) + (f (t (a • U)) a - f (m U a) (t U))
  refine ⟨q,fun U a h ha => ?_,fun U h a b => ?_⟩
  · dsimp only [q,m]
    rw [ha]
    exact h.2 (t U) a ha
  have hm (U : Set ℍ) (a : Word) : m U a • t U • U = t U • U := by
    dsimp only [m]
    rw [mul_smul,inv_smul_smul,mul_smul,ht]
  have he : m U (a*b) = m (b • U) a * m U b := by
    dsimp only [m]
    rw [← mul_smul]
    group
  have ha := hm (b • U) a
  rw [ht] at ha
  have h₀ := (h (t U)).1 _ _ ha (hm U b)
  have h₁ := hf (t (a • b • U)) a b
  have h₂ := hf (m (b • U) a) (t (b • U)) b
  have h₃ := hf (m (b • U) a) (m U b) (t U)
  have he' (U : Set ℍ) (a : Word) : m U a * t U = t (a • U) * a := by
    dsimp only [m]
    rw [inv_mul_cancel_right]
  rw [barBoundary] at h₁ h₂ h₃
  rw [he'] at h₂ h₃
  dsimp only [q]
  rw [he,ht,mul_smul]
  linarith only [h₀,h₁,h₂,h₃]

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
