import Papers.WP.Proof.AlgebraicGeometry.ActualClosedUnionGroundLinearSectionExact
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The original attaching difference has rank one when the two
closed parts have only constant global sections and meet. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of K)) (I J : X.IdealSheafData)

private abbrev Part (L : X.IdealSheafData) :=
  (actualClosedPartGroundStructureSheaf q L).obj.obj (op ⊤)

private abbrev Rings (L : X.IdealSheafData) := Γ(L.subscheme, L.subschemeι ⁻¹ᵁ ⊤)

private abbrev Diff := actualClosedUnionSectionDifferenceLinear q I J ⊤

/-- If both closed parts have only scalar global functions and the actual
intersection is nonempty, the image of their original restriction
difference consists exactly of the scalar diagonal. -/
theorem actualClosedUnionSectionDifference_range_eq_span_one
    (hI : Module.finrank K (Part q I) = 1) (hJ : Module.finrank K (Part q J) = 1)
    (hW : (1 : Rings (I ⊔ J)) ≠ 0) :
    LinearMap.range (Diff q I J) =
      Submodule.span K ({(1 : Rings (I ⊔ J))} : Set (Part q (I ⊔ J))) := by
  let L : Part q I →ₗ[K] Part q (I ⊔ J) :=
    ((actualClosedPartGroundStructureInclusion q (le_sup_left : I ≤ I ⊔ J)).hom.app (op ⊤)).hom
  let R : Part q J →ₗ[K] Part q (I ⊔ J) :=
    ((actualClosedPartGroundStructureInclusion q (le_sup_right : J ≤ I ⊔ J)).hom.app (op ⊤)).hom
  let oneI : Part q I := (1 : Rings I)
  let oneJ : Part q J := (1 : Rings J)
  let oneW : Part q (I ⊔ J) := (1 : Rings (I ⊔ J))
  have hL : L oneI = oneW := by
    change (actualClosedPartGroundStructureInclusion q le_sup_left).hom.app (op ⊤) oneI = oneW
    rw [actualClosedPartGroundStructureInclusion_app]
    exact map_one (idealSheafClosedInclusion_app (le_sup_left : I ≤ I ⊔ J) (⊤ : X.Opens)).hom
  have hR : R oneJ = oneW := by
    change (actualClosedPartGroundStructureInclusion q le_sup_right).hom.app (op ⊤) oneJ = oneW
    rw [actualClosedPartGroundStructureInclusion_app]
    exact map_one (idealSheafClosedInclusion_app (le_sup_right : J ≤ I ⊔ J) (⊤ : X.Opens)).hom
  have hI₀ : oneI ≠ 0 := fun h => hW (hL.symm.trans (h ▸ map_zero L))
  have hJ₀ : oneJ ≠ 0 := fun h => hW (hR.symm.trans (h ▸ map_zero R))
  change LinearMap.range (Diff q I J) = Submodule.span K ({oneW} : Set (Part q (I ⊔ J)))
  apply le_antisymm
  · rintro z ⟨⟨a, b⟩, rfl⟩
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' oneI hI₀).mp hI a
    obtain ⟨d, rfl⟩ := (finrank_eq_one_iff_of_nonzero' oneJ hJ₀).mp hJ b
    change L (c • oneI) - R (d • oneJ) ∈ Submodule.span K ({oneW} : Set (Part q (I ⊔ J)))
    rw [map_smul, map_smul, hL, hR, ← sub_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · apply Submodule.span_le.mpr
    rintro _ rfl
    refine ⟨(oneI, 0), ?_⟩
    change L oneI - R 0 = oneW
    rw [map_zero, sub_zero, hL]

/-- The actual global attaching difference has rank one under these
original cohomological and nonempty-intersection conditions. -/
theorem actualClosedUnionSectionDifference_finrank_range_one
    (hI : Module.finrank K (Part q I) = 1) (hJ : Module.finrank K (Part q J) = 1)
    (hW : (1 : Rings (I ⊔ J)) ≠ 0) :
    Module.finrank K (LinearMap.range (Diff q I J)) = 1 := by
  rw [actualClosedUnionSectionDifference_range_eq_span_one q I J hI hJ hW]
  exact finrank_span_singleton hW

end WP.AlgebraicGeometry.MarkedCurves
