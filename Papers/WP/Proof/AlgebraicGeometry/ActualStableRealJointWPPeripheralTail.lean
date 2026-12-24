import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFilledDeck

/-! A map taking one centre to another must send some point into both corresponding cusp tails. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open Function.Periodic
open scoped UpperHalfPlane Manifold

namespace Filling
open WP.Geometry.HyperbolicModel IsManifold


variable (Γ Δ : Subgroup SL₂) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
local notation "π₀" => OrbitSurface.projection Γ
local notation "π₁" => OrbitSurface.projection Δ

local notation "end₀" a => newPoint Γ (Quotient.mk (parabolicCuspSetoid Γ) a)
local notation "end₁" b => newPoint Δ (Quotient.mk (parabolicCuspSetoid Δ) b)

theorem in_tail (a : primitiveParabolics Γ) (p : OrbitSurface Γ) :
    oldPoint Γ p ∈ (chartAt ℂ (end₀ a)).source ↔ p ∈ cuspRegion Γ fillCut a.val := by
  let c := Quotient.mk (parabolicCuspSetoid Γ) a
  have he := oldPoint_mem_center_source_iff Γ c p
  exact he.trans (iff_of_eq (congrArg (fun U => p ∈ U)
    (range_classDiskMap Γ fillCut fillCut_pos c)))

theorem joint_tail (f : FilledPoint Γ → FilledPoint Δ) (hf : Continuous f)
    (a : primitiveParabolics Γ) (b : primitiveParabolics Δ) (he : f (end₀ a) = end₁ b) :
    ∃ z : ℍ, z ∈ displacementRegion a.val fillCut ∧
      f (oldPoint Γ (π₀ z)) ∈ (chartAt ℂ (end₁ b)).source := by
  let U := (chartAt ℂ (end₀ a)).source ∩ f ⁻¹' (chartAt ℂ (end₁ b)).source
  have ho : U ∈ 𝓝 (end₀ a) := inter_mem
    ((chartAt ℂ (end₀ a)).open_source.mem_nhds (mem_chart_source ℂ _))
    (hf.continuousAt.preimage_mem_nhds ((chartAt ℂ (end₁ b)).open_source.mem_nhds
      (he.symm ▸ mem_chart_source ℂ (f (end₀ a)))))
  obtain ⟨_, hv, ⟨p, rfl⟩⟩ :=
    mem_closure_iff_nhds.mp (denseRange_oldPoint Γ (end₀ a)) U ho
  obtain ⟨z, hz, hz'⟩ := (in_tail Γ a p).mp hv.1
  exact ⟨z, hz, by rw [hz']; exact hv.2⟩

theorem unoriented_peripheral (f : FilledPoint Γ → FilledPoint Δ) (hf : Continuous f)
    (A : SL₂) (B : Γ ≃* Δ) (h : ∀ z : ℍ, oldPoint Δ (π₁ (A • z)) = f (oldPoint Γ (π₀ z)))
    (hb : ∀ (b : Γ) (z : ℍ), A • (b • z) = B b • (A • z))
    (a : primitiveParabolics Γ) (b : primitiveParabolics Δ) (he : f (end₀ a) = end₁ b) :
    ∃ c : Δ, b.val = c * B a.val * c⁻¹ ∨ b.val = c * (B a.val)⁻¹ * c⁻¹ := by
  obtain ⟨z, hz, ht⟩ := joint_tail Γ Δ f hf a b he
  rw [← h] at ht
  apply primitive_conjugate_of_cuspRegion_inter Δ fillCut fillCut_small _ _
    (deck_primitive Γ Δ A B hb _ a.property) b.property _ _ ((in_tail Δ b _).mp ht)
  refine ⟨A • z, ?_, rfl⟩
  change dist (A • z) (B a.val • (A • z)) < 2 * fillCut
  rw [← hb, (isometry_smul ℍ A).dist_eq]
  exact hz

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
