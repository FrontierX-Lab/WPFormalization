import Papers.WP.Proof.Geometry.FiniteAffineHull
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Complex.Basic

noncomputable section
open Set Metric
open scoped Pointwise
open WP.Geometry.FiniteHalfspaces

namespace WP.Geometry.PlanarFaces

variable {ι : Type*}

/-- The actual contact with one of the original affine supporting hyperplanes. -/
def affineContact (f : ι → ℂ →ᴬ[ℝ] ℝ) (i : ι) : Set ℂ :=
  {z ∈ affineRegion f | f i z = 0}

theorem convex_affineContact (f : ι → ℂ →ᴬ[ℝ] ℝ) (i : ι) :
    Convex ℝ (affineContact f i) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_affineRegion f hx.1 hy.1 ha hb hab, ?_⟩
  change f i (a • x + b • y) = 0
  rw [show f i (a • x + b • y) = a • f i x + b • f i y from
    Convex.combo_affine_apply (f := (f i).toAffineMap) hab, hx.2, hy.2]
  simp

/-- Contact faces are proved extreme subsets of the same full affine region. -/
theorem isExtreme_affineContact (f : ι → ℂ →ᴬ[ℝ] ℝ) (i : ι) :
    IsExtreme ℝ (affineRegion f) (affineContact f i) := by
  refine ⟨fun _ h => h.1, ?_⟩
  intro x hx y hy z hz hseg
  rcases hseg with ⟨a, b, ha, hb, hab, hxyz⟩
  have he : a * f i x + b * f i y = 0 := by
    have hh := Convex.combo_affine_apply (f := (f i).toAffineMap) (x := x) (y := y) hab
    change f i (a • x + b • y) = a * f i x + b * f i y at hh
    rw [hxyz, hz.2] at hh
    exact hh.symm
  refine ⟨hx, le_antisymm (hx i) ?_⟩
  have hby : b * f i y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le (hy i)
  nlinarith

/-- A nonconstant real affine fiber in the actual complex plane is collinear. -/
theorem collinear_affineContact (f : ι → ℂ →ᴬ[ℝ] ℝ) (i : ι)
    (hi : (f i).contLinear ≠ 0) : Collinear ℝ (affineContact f i) := by
  have hl : (f i).contLinear.toLinearMap ≠ 0 := by
    intro h
    apply hi
    ext z
    exact LinearMap.congr_fun h z
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hl
  have hle : vectorSpan ℝ (affineContact f i) ≤ LinearMap.ker (f i).contLinear.toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change (f i).contLinear (x - y) = 0
    rw [← vsub_eq_sub, ContinuousAffineMap.contLinear_map_vsub, hx.2, hy.2]
    simp
  apply collinear_iff_finrank_le_one.mpr
  have hd := Submodule.finrank_mono hle
  rw [Complex.finrank_real_complex] at hker
  omega

/-- A nonconstant contact hyperplane is a genuine supporting boundary, not an arbitrary
line through a point of the region. -/
theorem affineContact_subset_frontier (f : ι → ℂ →ᴬ[ℝ] ℝ) (i : ι)
    (hi : (f i).contLinear ≠ 0) : affineContact f i ⊆ frontier (affineRegion f) := by
  have hl : (f i).toAffineMap.linear ≠ 0 := by
    intro h
    apply hi
    ext z
    exact LinearMap.congr_fun h z
  have hsurj : Function.Surjective (f i) :=
    (f i).toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hl)
  have hopen : IsOpenMap (f i) := (f i).toAffineMap.isOpenMap (f i).continuous hsurj
  intro x hx
  apply (mem_frontier_iff_notMem_interior hx.1).mpr
  intro hxint
  have hsub : affineRegion f ⊆ (f i) ⁻¹' Iic 0 := fun _ hz => hz i
  have ht := interior_mono hsub hxint
  rw [← hopen.preimage_interior_eq_interior_preimage (f i).continuous (Iic 0), interior_Iic] at ht
  change f i x < 0 at ht
  rw [hx.2] at ht
  exact lt_irrefl 0 ht

end WP.Geometry.PlanarFaces
