import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAnalyticTransport

/-! The physical moduli point is determined by the pointed algebraic curve. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)

namespace Surface

variable {C} {C' : StableMarkedCurveFamily G₀ g n} (a : C ⟶ C')


open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods.Filling
variable [Smooth C.prestable.projection] [Smooth C'.prestable.projection]
local notation "P₁" => actualWPPeripheral g n hr
variable (ρ σ : MarkedRepresentation (actualWPPeripheral g n hr) 0)

variable (C) in
def UniformizedBy : Prop :=
  ∃ e : Surface hr C ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (markedImage ρ),
    ∀ i, e (marked hr i) = markedCentre ρ i

include a in
theorem UniformizedBy.arrow (h : UniformizedBy hr C ρ) (h' : UniformizedBy hr C' σ) :
    toModuli ρ = toModuli σ := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  apply actual_moduli_eq hr ρ σ (f.symm.trans ((analyticTransport hr a).trans g))
  intro i
  change g (transport hr a (f.symm (markedCentre ρ i))) = markedCentre σ i
  rw [← hf, f.symm_apply_apply, transport_marked, hg]

theorem UniformizedBy.unique (h : UniformizedBy hr C ρ) (h' : UniformizedBy hr C σ) :
    toModuli ρ = toModuli σ :=
  UniformizedBy.arrow hr (𝟙 C) ρ σ h h'

variable (C) in
def physicalPoint (h : ∃ ρ : MarkedRepresentation P₁ 0, UniformizedBy hr C ρ) :
    Moduli P₁ 0 := toModuli h.choose

include a in
theorem physicalPoint_arrow (h : ∃ ρ, UniformizedBy hr C ρ) (h' : ∃ σ, UniformizedBy hr C' σ) :
    physicalPoint hr C h = physicalPoint hr C' h' :=
  UniformizedBy.arrow hr a _ _ h.choose_spec h'.choose_spec

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
