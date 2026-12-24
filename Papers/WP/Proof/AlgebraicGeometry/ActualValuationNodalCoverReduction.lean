import Papers.WP.Proof.AlgebraicGeometry.ActualValuationPrestableSpecialization
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFibreCoverPencil
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableValuationContraction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFibreComponentCount

/-! A nodal finite cover of a stable pointed target yields an actual stable unmarked model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection

open IsLocalRing

open Opposite TopologicalSpace TensorProduct Polynomial
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus


open WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1

local notation:max "pt " R:max => Spec (CommRingCat.of R)

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Algebra ℂ V]
  {K : Type} [Field K] [Algebra V K] [IsFractionRing V K] [IsAlgClosed K]
  {g m n d : ℕ} {N : Scheme.{0}}

theorem prestable (F : StableMarkedCurveFamily (pt K) g m)
    (T : StableMarkedCurveFamily (pt V) d n) (ht : 2 < 2 * d + n)
    (j : N ⟶ T.prestable.curve) [IsFinite j]
    (π : N ⟶ pt V) [Flat π] [IsProper π] [LocallyOfFinitePresentation π]
    [GeometricallyReduced π] (hj : j ≫ T.prestable.projection = π)
    (i : F.prestable.curve ⟶ N) (hi : IsPullback i F.prestable.projection π (Spec.algebraMap V K))
    (hn : HasActualNodalFieldFibres π) :
    ∀ (L : Type) [Field L] (w : pt L ⟶ pt V),
      Nonempty (PrestableFieldFibre (pullback.snd π w) g) := by
  let _ : IsAlgClosed (ResidueField V) :=
    IntegralCover.closed_image K (residue V) residue_surjective
  obtain ⟨ρ,f,_,hf⟩ := pencil T ht
  have he : (j ≫ f) ≫ toBase ℂ V ρ = π := by rw [Category.assoc,hf,hj]
  let _ : Flat ((j ≫ f) ≫ toBase ℂ V ρ) := he.symm ▸ (inferInstance : Flat π)
  let _ : LocallyOfFinitePresentation ((j ≫ f) ≫ toBase ℂ V ρ) :=
    he.symm ▸ (inferInstance : LocallyOfFinitePresentation π)
  let _ : Flat (j ≫ f) := flat (j ≫ f) (he.symm ▸ hn)
  obtain ⟨U,hU,hA,hW,_,_⟩ := free_cover π (j ≫ f) he
  exact specialize π (BoundedPole.field_fibre F) hi hn U hU hA hW

theorem model (h : 2 < 2 * g) (F : StableMarkedCurveFamily (pt K) g 0)
    (T : StableMarkedCurveFamily (pt V) 0 n) (ht : 2 < n)
    (j : N ⟶ T.prestable.curve) [IsFinite j]
    [Flat (j ≫ T.prestable.projection)] [IsProper (j ≫ T.prestable.projection)]
    [LocallyOfFinitePresentation (j ≫ T.prestable.projection)]
    [GeometricallyReduced (j ≫ T.prestable.projection)]
    (i : F.prestable.curve ⟶ N) (hi : IsPullback i F.prestable.projection
      (j ≫ T.prestable.projection) (Spec.algebraMap V K))
    (hn : HasActualNodalFieldFibres (j ≫ T.prestable.projection)) :
    SepTree.Attach.ModelExists V F :=
  Contract.model h F _ i hi (prestable F T (by omega) j _ rfl i hi hn)
end WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection
