import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.ActualEnergyTargets
import Papers.WP.Proof.Geometry.ActualConvexDomainQuotientSurface

/-! A TYPE-only Neumann-form target on the already constructed actual domain quotient.
The form below is defined from literal weak derivatives on interior(C), with
free boundary values. It is not a form on Cc-infinity of the open interior.
No inhabitant, spectral comparison, gap or paper conclusion is supplied.
-/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar.ClassicalTargets

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ)

abbrev DomainL2 := Lp ℂ 2 (canonicalArea Γ C)

def planeInterior : Set Plane :=
  {p | ∃ hp : 0 < p.2, (⟨⟨p.1, p.2⟩, hp⟩ : ℍ) ∈ interior C}

/-- The actual domain projection; the base only totalizes values outside C. -/
def domainPlaneLift (hI : (interior C).Nonempty) (u : Space Γ C → ℂ) (p : Plane) : ℂ :=
  if hp : 0 < p.2 then u (projection Γ C (basePoint C hI) ⟨⟨p.1, p.2⟩, hp⟩) else 0

def domainGradientEnergy (gx gy : Plane → ℂ) : ℝ≥0∞ :=
  ∫⁻ z : ℍ in OrbitSurface.fundamentalDomain Γ ∩ C,
    ENNReal.ofReal (z.im ^ 2 *
      (‖gx (z.re, z.im)‖ ^ 2 + ‖gy (z.re, z.im)‖ ^ 2))

/-- No vanishing boundary trace is imposed: this is the Neumann form domain. -/
def domainWeakEnergy (hI : (interior C).Nonempty) (u : Space Γ C → ℂ) : ℝ≥0∞ :=
  ⨅ gx : Plane → ℂ, ⨅ gy : Plane → ℂ,
    ⨅ (_h : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy),
      domainGradientEnergy Γ C gx gy

/-- Infimum over actual representatives, rather than an unproved chosen representative. -/
def neumannFormEnergy (hI : (interior C).Nonempty) (v : DomainL2 Γ C) : ℝ≥0∞ :=
  ⨅ u : Space Γ C → ℂ, ⨅ hu : MemLp u 2 (canonicalArea Γ C),
    ⨅ (_h : hu.toLp u = v), domainWeakEnergy Γ C hI u

/-- The usual extended dual form of the proposed operator on this same Hilbert space. -/
def domainOperatorEnergy (A : DomainL2 Γ C →ₗ.[ℂ] DomainL2 Γ C)
    (u : DomainL2 Γ C) : ℝ≥0∞ :=
  ⨆ v : A.domain,
    ENNReal.ofReal (2 * (inner ℂ u (A v)).re - (inner ℂ (v : DomainL2 Γ C) (A v)).re)

/-- Ordinary closed-form representation on an actual complete smooth geodesic domain.
The geometric assumptions are the original actual domain predicates. All energy
and Hilbert-space objects are fixed by that domain; no star or sparse estimate
is present. This proposition has no inhabitant in the source proposal. -/
def NeumannRealizationTarget (hI : (interior C).Nonempty) : Prop :=
  ∀ (_hInv : Invariant Γ C) (_hc : IsClosed C) (_hconv : GeodesicallyConvex C)
    (_hgeo : LocallyGeodesicBoundary C)
    (_hfinite : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤),
    ∃ A : DomainL2 Γ C →ₗ.[ℂ] DomainL2 Γ C,
      IsSelfAdjoint A ∧
      (∀ v : A.domain, 0 ≤ (inner ℂ (v : DomainL2 Γ C) (A v)).re) ∧
      ∀ v : DomainL2 Γ C, domainOperatorEnergy Γ C A v = neumannFormEnergy Γ C hI v

end WP.V5.Stage1.FermiCollar.ClassicalTargets
