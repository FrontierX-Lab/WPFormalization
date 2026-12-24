import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMarkingDescent

/-! The physical conjugator induces a pointed analytic diffeomorphism of the compact curves. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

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
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift


open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Spectral.ActualCuspCountProof

open WP.V5.Local.WPSource
open WP.V5.GenuineChildCut

variable {g n : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "G₀" => BorderedWP.markedImage ρ
local notation "Δ₀" => linearGroup G₀

variable (σ : BorderedWP.MarkedRepresentation P 0)
local notation "G₁" => BorderedWP.markedImage σ
local notation "Δ₁" => linearGroup G₁
local notation "q₀" => (QuotientGroup.mk' _ : SL₂ →* PSL2)
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ₀
local notation "π₁" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ₁
variable {α : SL₂}

namespace Identifies

variable (h : Identifies ρ σ α)

theorem at_label (i : Fin n) : ContinuousAt (h.extend ρ σ) (markedCentre ρ i) := by
  obtain ⟨b, hb⟩ := h.word_action ρ σ i
  have he (z : ℍ) : h.extend ρ σ (oldPoint Δ₀ (π₀ z)) =
      oldPoint Δ₁ (π₁ ((α * b.val) • z)) := by
    rw [project, mul_smul]
    exact congrArg (oldPoint Δ₁) (h.equivalent ρ σ b z).symm
  exact centre_continuous Δ₀ Δ₁ (h.extend ρ σ) (α * b.val) he
    (word ρ i) (word σ i) (h.marked ρ σ i) hb

theorem analytic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (h.extend ρ σ) := by
  intro x
  cases x with
  | inl p => exact old_analytic Δ₀ Δ₁ _ α (h.project ρ σ) p
  | inr c =>
    obtain ⟨i, rfl⟩ := (ends ρ).surjective c
    exact analytic_centre Δ₀ Δ₁ _ α (h.project ρ σ) _ (h.at_label ρ σ i)

theorem left {β : SL₂} (k : Identifies σ ρ β) (he : β = α⁻¹)
    (x : CompleteSurface G₀) : k.extend σ ρ (h.extend ρ σ x) = x := by
  subst β
  cases x with
  | inl p =>
    obtain ⟨z, rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective Δ₀ p
    change _ = oldPoint Δ₀ (π₀ z)
    exact (congrArg (fun u : ℍ => oldPoint Δ₀ (π₀ u)) (inv_smul_smul α z))
  | inr c =>
    obtain ⟨i, rfl⟩ := (ends ρ).surjective c
    change k.extend σ ρ (h.extend ρ σ (markedCentre ρ i)) = markedCentre ρ i
    rw [marked, marked]

def equivalence : CompleteSurface G₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface G₁ :=
  let k := h.inverse ρ σ
  ⟨⟨h.extend ρ σ, k.extend σ ρ, h.left ρ σ k rfl, k.left σ ρ h (inv_inv _).symm⟩,
    h.analytic ρ σ, k.analytic σ ρ⟩

end Identifies

theorem equivalence_of_moduli_eq (h : BorderedWP.toModuli ρ = BorderedWP.toModuli σ) :
    ∃ e : CompleteSurface G₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface G₁,
      ∀ i, e (markedCentre ρ i) = markedCentre σ i := by
  obtain ⟨_, he⟩ := identifies_of_moduli_eq ρ σ h
  exact ⟨he.equivalence ρ σ, he.marked ρ σ⟩

theorem actual_moduli_iff (hr : 2 < 2 * g + n)
    (r s : BorderedWP.MarkedRepresentation (actualWPPeripheral g n hr) 0) :
    BorderedWP.toModuli r = BorderedWP.toModuli s ↔
      ∃ e : CompleteSurface (BorderedWP.markedImage r) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
        CompleteSurface (BorderedWP.markedImage s),
        ∀ i, e (markedCentre r i) = markedCentre s i :=
  ⟨equivalence_of_moduli_eq r s, fun ⟨e, he⟩ => actual_moduli_eq hr r s e he⟩

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
