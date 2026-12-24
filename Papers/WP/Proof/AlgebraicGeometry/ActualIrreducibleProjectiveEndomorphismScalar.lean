import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Topology.Irreducible

/-! An endomorphism that fixes every line of an irreducible spanning
projective family is scalar. The eigenspace loci are projective linear cuts. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry

universe u v w

/-- Representatives of an irreducible spanning family determine its
ambient endomorphism up to scalar when all its lines are fixed. -/
theorem actualIrreducibleProjectiveEndomorphism_eq_scalar
    {K : Type u} {V : Type v} {X : Type w}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [TopologicalSpace X] [IrreducibleSpace X] (f : Module.End K V) (v : X → V)
    (hne : ∀ x, v x ≠ 0) (hspan : Submodule.span K (Set.range v) = ⊤)
    (hfix : ∀ x, ∃ μ : K, f (v x) = μ • v x)
    (hclosed : ∀ μ : K, IsClosed {x | v x ∈ f.eigenspace μ}) :
    ∃ μ : K, f = μ • LinearMap.id := by
  classical
  let L (μ : f.Eigenvalues) : Set X := {x | v x ∈ f.eigenspace (μ : K)}
  let D : Finset (Set X) := Finset.univ.image L
  have hD : ∀ s ∈ D, IsClosed s := by
    intro s hs
    obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp hs
    exact hclosed μ
  have hCover : (Set.univ : Set X) ⊆ ⋃₀ (D : Set (Set X)) := by
    intro x _
    obtain ⟨μ, hμ⟩ := hfix x
    have hm : v x ∈ f.eigenspace μ := Module.End.mem_eigenspace_iff.mpr hμ
    have hv : f.HasEigenvalue μ := Module.End.hasEigenvalue_iff.mpr (by
      intro h
      exact hne x (by simpa only [h, Submodule.mem_bot] using hm))
    let e : f.Eigenvalues := ⟨μ, hv⟩
    exact Set.mem_sUnion.mpr ⟨L e, Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩, hm⟩
  obtain ⟨s, hs, hAll⟩ := isIrreducible_iff_sUnion_isClosed.mp
    (IrreducibleSpace.isIrreducible_univ X) D hD hCover
  obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp hs
  have hSpanLe : Submodule.span K (Set.range v) ≤ f.eigenspace (μ : K) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact hAll (Set.mem_univ x)
  rw [hspan] at hSpanLe
  refine ⟨(μ : K), LinearMap.ext fun y => ?_⟩
  exact Module.End.mem_eigenspace_iff.mp (hSpanLe (Submodule.mem_top : y ∈ ⊤))

end WP.AlgebraicGeometry
