import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMarkedDegree
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.PeripheralCuspClassEquivalence
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus

/-! Characters supported at any two cusps of any finite-area reference. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

open WP.Topology WP.Topology.CanonicalOrientableBoundary
open LeanEval.Topology.ClassificationOfSurfaces

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge PhysicalCuspLabels Set
open scoped UpperHalfPlane MatrixGroups

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

theorem ambient_cusp_pair (hf : OrbitSurface.area Δ univ ≠ ⊤) :
    ∀ [DecidableEq (ParabolicCuspClass Δ)] (t i : ParabolicCuspClass Δ),
      ∃ χ : Δ → ℝ, (∀ a c, χ (a * c) = χ a + χ c) ∧ ∀ k : ParabolicCuspClass Δ,
        |χ (cuspClassPrimitive Δ k).val| =
          |(if t = k then 1 else 0) - (if i = k then 1 else 0)| := by
  let z : ℍ := default
  rw [← pieceGroup_empty Δ z]
  intro inst t i
  exact marked_cusp_pair Δ ∅ (by simp) (by simp) z
    (by simp [cutOpen, upstairsCut, cutTrace]) hf t i

theorem absolute_character_class (χ : Δ → ℝ) (hχ : ∀ a c, χ (a * c) = χ a + χ c)
    (a : primitiveParabolics Δ) :
    |χ (cuspClassPrimitive Δ (Quotient.mk _ a)).val| = |χ a.val| := by
  let b := cuspClassPrimitive Δ (Quotient.mk _ a)
  have he : Quotient.mk (parabolicCuspSetoid Δ) a = Quotient.mk _ b :=
    (Quotient.out_eq _).symm
  have h₀ := hχ 1 1
  rw [one_mul] at h₀
  have hinv (d : Δ) : χ d⁻¹ = -χ d := by
    have h := hχ d d⁻¹
    rw [mul_inv_cancel] at h
    linarith
  change |χ b.val| = _
  obtain ⟨d,hd|hd⟩ := (parabolicCuspClass_eq_iff Δ a b).mp he
  · rw [hd,hχ,hχ,hinv]
    congr 1
    ring
  rw [hd,hχ,hχ,hinv,hinv,show χ d + -χ a.val + -χ d = -χ a.val by ring,abs_neg]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
