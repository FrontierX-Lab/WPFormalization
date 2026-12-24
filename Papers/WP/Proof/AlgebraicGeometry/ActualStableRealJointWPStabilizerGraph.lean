import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPClassLifts

/-! Pointed analytic automorphisms and mapping classes have a common lift relation. -/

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


open WP.V5.Local.BorderedSource WP.V5.Spectral.PantsConjugacyProof
open WP.Geometry.HyperbolicModel.Axial
local notation "q₀" => (QuotientGroup.mk' _ : SL₂ →* PSL2)
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ₀

variable {M : GeometricMarkingGroup P} (C : BorderedWP.InversePrecompositionAction P 0 M)
  {b c : M.geometricAut} {α β : SL₂}
local notation "mc" => mappingClassOf P M


def PointedAut :=
  {e : CompleteSurface G₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface G₀ //
    ∀ i, e (markedCentre ρ i) = markedCentre ρ i}

def Represents (s : BorderedWP.actualStabilizer P 0 C (BorderedWP.toMarkedClass ρ))
    (f : PointedAut ρ) : Prop :=
  ∃ b : M.geometricAut, mc b = s.val ∧
    ∃ α : SL₂, Induces ρ b α ∧
      ∀ z : ℍ, f.val (oldPoint Δ₀ (π₀ z)) = oldPoint Δ₀ (π₀ (α • z))

theorem Represents.eq_iff {s t : BorderedWP.actualStabilizer P 0 C (BorderedWP.toMarkedClass ρ)}
    {f g : PointedAut ρ} (hf : Represents ρ C s f) (hg : Represents ρ C t g) :
    s = t ↔ f = g := by
  obtain ⟨b, hb, A, hA, he⟩ := hf
  obtain ⟨c, hc, B, hB, hi⟩ := hg
  rw [Subtype.ext_iff, ← hb, ← hc, hA.iff_projection ρ hB]
  constructor
  · intro h
    apply Subtype.ext
    apply Diffeomorph.ext
    intro p
    cases p with
    | inl y =>
      obtain ⟨z, rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective Δ₀ y
      exact (he z).trans ((congrArg (oldPoint Δ₀) (h z)).trans (hi z).symm)
    | inr u =>
      obtain ⟨i, rfl⟩ := (ends ρ).surjective u
      exact (f.property i).trans (g.property i).symm
  · rintro rfl z
    exact (oldPoint_isOpenEmbedding Δ₀).injective ((he z).symm.trans (hi z))

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
