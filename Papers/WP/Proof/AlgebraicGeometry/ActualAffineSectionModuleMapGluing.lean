import Papers.WP.Proof.AlgebraicGeometry.ActualAffineHomSectionEvaluation
import Papers.WP.Proof.AlgebraicGeometry.AffineOpenModuleScalarComparison
import Papers.WP.Proof.Geometry.OriginalExtAmbientTwist

/-! Linear maps of the original affine section modules glue when they
commute with the literal restrictions of sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct
open scoped TensorProduct
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Gluing

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} (M N : X.Modules) [M.IsQuasicoherent]

private theorem affineRestriction_span {U V : X.affineOpens} (h : V.val ≤ U.val) :
    Submodule.span Γ(X, V.val) (Set.range (openModuleRestriction M h)) = ⊤ := by
  let f := openCoefficientRestriction h
  let : Algebra Γ(X, U.val) Γ(X, V.val) := f.toAlgebra
  let e : Γ(X, V.val) ⊗[Γ(X, U.val)] Γ(M, U.val) ≃ₗ[Γ(X, V.val)] Γ(M, V.val) :=
    (affineOpenModuleScalarComparison M U.property V.property h).toLinearEquiv
  let W := Submodule.span Γ(X, V.val) (Set.range (openModuleRestriction M h))
  apply top_unique
  intro x _
  obtain ⟨y, hy⟩ := e.surjective x
  change x ∈ W
  rw [← hy]
  refine TensorProduct.inductionOn (motive := fun z => e z ∈ W) y ?_ ?_
  · intro r m
    have he : e ((1 : Γ(X, V.val)) ⊗ₜ[Γ(X, U.val)] m) = openModuleRestriction M h m :=
      affineOpenModuleScalarComparison_one_tmul M U.property V.property h m
    have hr : r ⊗ₜ[Γ(X, U.val)] m = r • ((1 : Γ(X, V.val)) ⊗ₜ[Γ(X, U.val)] m) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    change e (r ⊗ₜ[Γ(X, U.val)] m) ∈ W
    rw [hr, map_smul, he]
    exact W.smul_mem _ (Submodule.subset_span ⟨m, rfl⟩)
  · intro a b ha hb
    rw [map_add]
    exact W.add_mem ha hb

private abbrev localSection (U : X.affineOpens)
    (f : Γ(M, U.val) →ₗ[Γ(X, U.val)] Γ(N, U.val)) : HomSection X M N U.val :=
  (actualAffineHomSectionEquiv M N U.property).symm f

private theorem evaluation_localSection (U : X.affineOpens)
    (f : Γ(M, U.val) →ₗ[Γ(X, U.val)] Γ(N, U.val)) :
    actualHomSectionEvaluation M N (localSection M N U f) = f := by
  rw [← actualAffineHomSectionEquiv_apply M N U.property, LinearEquiv.apply_symm_apply]

private theorem restrict_localSection {U V : X.affineOpens} (h : V.val ≤ U.val)
    (f : Γ(M, U.val) →ₗ[Γ(X, U.val)] Γ(N, U.val))
    (g : Γ(M, V.val) →ₗ[Γ(X, V.val)] Γ(N, V.val))
    (hf : ∀ s, g (openModuleRestriction M h s) = openModuleRestriction N h (f s)) :
    restrict X M N h (localSection M N U f) = localSection M N V g := by
  apply (actualAffineHomSectionEquiv M N V.property).injective
  simp only [actualAffineHomSectionEquiv_apply]
  apply LinearMap.ext_on_range (affineRestriction_span M (U := U) (V := V) h)
  intro s
  rw [actualHomSectionEvaluation_restrict, evaluation_localSection, evaluation_localSection]
  exact (hf s).symm

section AffineCover

variable [X.IsSeparated]

private abbrev overlap {ι : Type*} (U : ι → X.affineOpens) (i j : ι) : X.affineOpens :=
  ⟨(U i).val ⊓ (U j).val, (U i).property.inf (U j).property⟩

set_option maxHeartbeats 1400000 in
-- Glue the actual Hom sections before evaluating them in their original affine rings.
/-- Compatible linear maps of actual sections on an affine cover descend to
a genuine module morphism on the original separated scheme. -/
theorem exists_actualModuleHom_of_affineCoverSectionMaps {ι : Type*}
    (U : ι → X.affineOpens) (hU : (⨆ i, (U i).val) = ⊤)
    (F : ∀ i, Γ(M, (U i).val) →ₗ[Γ(X, (U i).val)] Γ(N, (U i).val))
    (hF : ∀ i j,
      let W := overlap U i j
      ∃ G : Γ(M, W.val) →ₗ[Γ(X, W.val)] Γ(N, W.val),
        (∀ s : Γ(M, (U i).val), G (openModuleRestriction M inf_le_left s) =
          openModuleRestriction N inf_le_left (F i s)) ∧
        (∀ t : Γ(M, (U j).val), G (openModuleRestriction M inf_le_right t) =
          openModuleRestriction N inf_le_right (F j t))) :
    ∃ φ : M ⟶ N, ∀ i, actualHomSectionEvaluation M N (φ.over (U i).val) = F i := by
  let u (i : ι) := (U i).val
  let s (i : ι) := localSection M N (U i) (F i)
  have hCompat (i j : ι) :
      restrict X M N (inf_le_left : u i ⊓ u j ≤ u i) (s i) =
        restrict X M N (inf_le_right : u i ⊓ u j ≤ u j) (s j) := by
    obtain ⟨G, hi, hj⟩ := hF i j
    exact (restrict_localSection M N (V := overlap U i j) inf_le_left (F i) G hi).trans
      (restrict_localSection M N (V := overlap U i j) inf_le_right (F j) G hj).symm
  obtain ⟨φ, hφ⟩ := exists_globalHom X M N u hU s hCompat
  refine ⟨φ, fun i => ?_⟩
  rw [hφ i]
  exact evaluation_localSection M N (U i) (F i)

/-- A natural family of linear maps on all original affine section
modules of a separated scheme is induced by an actual module morphism. -/
theorem exists_actualModuleHom_of_affineSectionMaps
    (F : ∀ U : X.affineOpens, Γ(M, U.val) →ₗ[Γ(X, U.val)] Γ(N, U.val))
    (hF : ∀ (U V : X.affineOpens) (h : V.val ≤ U.val) (s : Γ(M, U.val)),
      F V (openModuleRestriction M h s) = openModuleRestriction N h (F U s)) :
    ∃ φ : M ⟶ N, ∀ U : X.affineOpens,
      actualHomSectionEvaluation M N (φ.over U.val) = F U := by
  let U : X.affineOpens → X.affineOpens := id
  have hU : (⨆ i, (U i).val) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨V, hV, hx, _⟩ :=
      exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) (by trivial)
    exact Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hx⟩
  refine exists_actualModuleHom_of_affineCoverSectionMaps M N U hU F ?_
  intro i j
  exact ⟨F (overlap U i j), hF i _ inf_le_left, hF j _ inf_le_right⟩

end AffineCover

end WP.AlgebraicGeometry.MarkedCurves
