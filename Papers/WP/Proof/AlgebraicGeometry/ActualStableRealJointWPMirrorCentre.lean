import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingLabelled

/-! A deck lift fixing a filled end preserves the primitive class up to inversion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped MatrixGroups UpperHalfPlane Topology ENNReal ContDiff Manifold
open Filter MeasureTheory Set
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
namespace Holonomy.Goldman.Periods.Filling.Developing
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open Axial Axial.Classification Axial.AxisClassification
variable {Γ Δ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
   [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk


open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.BorderedSource WP.V5.RawFibre.Cusps WP.V5.Stage1.CyclicUnfold
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Local.ConformalWitness.FilledComplex
namespace Mirror

local notation "clΓ" => Quotient.mk (parabolicCuspSetoid Γ)

theorem fixed_end (F : ℍ ≃ₜ ℍ) (e : Γ ≃* Γ)
    (hF : ∀ (a : Γ) z, F (a • z) = e a • F z) (h : ContractsEnds F Γ)
    (K : FilledPoint Γ ≃ₜ FilledPoint Γ)
    (hK : ∀ z, K (oldPoint Γ (OrbitSurface.projection Γ z)) =
      oldPoint Γ (OrbitSurface.projection Γ (F z)))
    (c : ParabolicCuspClass Γ) (hc : K (newPoint Γ c) = newPoint Γ c) :
    let a := (cuspClassPrimitive Γ c).val
    ∃ d : Γ, e a = d * a * d⁻¹ ∨ e a = d * a⁻¹ * d⁻¹ := by
  classical
  let a := cuspClassPrimitive Γ c
  let b : primitiveParabolics Γ := ⟨e a.val, primitive_image F e hF h c⟩
  have ha : clΓ a = c := Quotient.out_eq c
  let f (p : FilledPoint Γ) := if p = newPoint Γ c then newPoint Γ (clΓ b) else K p
  have hf (z) : f (oldPoint Γ (OrbitSurface.projection Γ z)) =
      oldPoint Γ (OrbitSurface.projection Γ (F z)) := by
    rw [← hK]
    exact ite_eq_right Sum.inl_ne_inr
  have ht := centre_limit F e hF h a b rfl f hf (by rw [ha]; exact ite_eq_left rfl)
  rw [ha] at ht
  have he : f (newPoint Γ c) = K (newPoint Γ c) := by
    let _ := mem_closure_iff_nhdsWithin_neBot.mp (denseRange_oldPoint Γ (newPoint Γ c))
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[range (oldPoint Γ)] newPoint Γ c)
      ht.continuousWithinAt K.continuous.continuousWithinAt ?_
    · filter_upwards [self_mem_nhdsWithin] with p hp
      obtain ⟨q, rfl⟩ := hp
      exact ite_eq_right Sum.inl_ne_inr
  rw [hc, show f (newPoint Γ c) = _ from ite_eq_left rfl] at he
  exact (parabolicCuspClass_eq_iff Γ a b).mp (ha.trans (Sum.inr.inj he).symm)

end Mirror
end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
