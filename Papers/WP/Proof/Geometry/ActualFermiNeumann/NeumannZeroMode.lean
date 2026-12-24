import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedDictionaries
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ConstantWeakEnergy
import Papers.WP.Proof.Geometry.ActualFermiNeumann.DualZeroMode

/-! A genuine consumer of the approved actual Neumann dictionary. The kernel
characterization and constant zero modes are proved from the literal weak form
and the dual supremum, rather than assumed in the Neumann source. -/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open ClassicalTargets

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (hI : (interior C).Nonempty)

/-- Every constant really belongs to the same finite-area domain L2 space. -/
theorem actual_domain_constant_memLp (hInv : Invariant Γ C) (hc : IsClosed C)
    (hfinite : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤) (c : ℂ) :
    MemLp (fun _ : Space Γ C => c) 2 (canonicalArea Γ C) := by
  have hmeasure : canonicalArea Γ C univ ≠ ⊤ := by
    rwa [canonicalArea_univ Γ C hInv hc]
  let : IsFiniteMeasure (canonicalArea Γ C) := ⟨lt_top_iff_ne_top.mpr hmeasure⟩
  exact memLp_const c

/-- A clean joint existence statement on the SAME actual quotient: the chosen
operator occurs only as a proof witness. No chosen ordinary operator is hidden
in the theorem's type. All constant representative zero modes are derived. -/
theorem actual_neumann_with_constant_zero_modes
    (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C)
    (hfinite : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤) :
    ∃ A : DomainL2 Γ C →ₗ.[ℂ] DomainL2 Γ C,
      IsSelfAdjoint A ∧
      (∀ v : A.domain, 0 ≤ (inner ℂ (v : DomainL2 Γ C) (A v)).re) ∧
      (∀ v : DomainL2 Γ C,
        domainOperatorEnergy Γ C A v = neumannFormEnergy Γ C hI v) ∧
      (∀ v : DomainL2 Γ C, neumannFormEnergy Γ C hI v = 0 ↔ v ∈ A.ker) ∧
      (∀ (c : ℂ) (hc : MemLp (fun _ : Space Γ C => c) 2 (canonicalArea Γ C)),
        hc.toLp (fun _ => c) ∈ A.ker) := by
  obtain ⟨A, hself, hpos, henergy⟩ :=
    ApprovedClassical.neumann_realization Γ C hI hInv hc hconv hgeo hfinite
  refine ⟨A, hself, hpos, henergy, ?_, ?_⟩
  · intro v
    rw [← henergy v]
    exact dualEnergy_eq_zero_iff A hself hpos v
  · intro c hconst
    apply dualEnergy_zero_mem_kernel A hself hpos
    change domainOperatorEnergy Γ C A _ = 0
    rw [henergy, neumannFormEnergy_const Γ C hI c hconst]

end WP.V5.Stage1.FermiCollar
