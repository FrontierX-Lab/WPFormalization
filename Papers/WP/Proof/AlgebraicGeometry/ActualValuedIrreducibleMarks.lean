import Papers.WP.Proof.AlgebraicGeometry.ActualGeometricIrreducibleScalar
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedSelectedExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOnePointExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkReduction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableIrreducibleMarkedDiagonal


/-! Extending retained and omitted markings on a fixed proper model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

variable {V L : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field L] [Algebra V L] [IsFractionRing V L] {g n m : ℕ}

local notation "k" => Spec (CommRingCat.of L)
local notation "S" => Spec (CommRingCat.of V)
local notation "η" => Spec.algebraMap V L

variable [IsAlgClosed L]

/-- On an irreducible original field curve every geometric fibre over the
given algebraically closed field remains irreducible. -/
theorem geometrically_irreducible (F : StableMarkedCurveFamily k g n)
    [IrreducibleSpace ↥F.prestable.curve] : ActualMarkedIrreducibleFibres F := by
  let := F.prestable.proper
  let := F.prestable.flat
  let := F.prestable.reduced
  let : IsReduced F.prestable.curve :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian F.prestable.projection
  let : IsIntegral F.prestable.curve := isIntegral_of_irreducibleSpace_of_isReduced _
  intro K _ _ y
  exact irreducible_base_change _ y

variable [Algebra ℂ V]

/-- The complete remaining data for marked extension consist of an actual
one-marked model, a specified generic isomorphism and sections for all labels. -/
def residual_marks (V : Type) [CommRing V] [IsDomain V] [ValuationRing V]
    (L : Type) [Field L] [Algebra V L] (i : Fin 1 ↪ Fin n)
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of L)) g n) : Prop :=
  ∃ (h : SelectedChart.StaysStable i F) (B : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g 1)
    (w : actualStableSelectedMarks i F h ⟶ cartesianStableFamily B (Spec.algebraMap V L))
    (s : Fin n → (Spec (CommRingCat.of V) ⟶ B.prestable.curve)),
    (∀ t, s t ≫ B.prestable.projection = 𝟙 _) ∧
    (∀ t, Spec.algebraMap V L ≫ s t = F.prestable.marks t ≫ w.iso.hom ≫
      pullback.fst B.prestable.projection (Spec.algebraMap V L)) ∧
    (∀ u, s (i u) = B.prestable.marks u) ∧ obstruction i B s

/-- For irreducible positive-genus curves with a chosen mark, resolving
specializations of the remaining labels suffices. -/
theorem positive_irreducible_extension (hg : 0 < g) (i : Fin 1 ↪ Fin n)
    (F : StableMarkedCurveFamily k g n) [IrreducibleSpace ↥F.prestable.curve]
    (h : Extension g 1 V L) :
    (∃ D : StableMarkedCurveFamily S g n, Nonempty (F ⟶ cartesianStableFamily D η)) ∨
      residual_marks V L i F := by
  have hs := actualSelectedOneStable (η ≫ Spec.algebraMap ℂ V) i F hg
    (geometrically_irreducible F)
  exact (selected_extension_or_obstruction i F hs h).imp_right (fun w => ⟨hs,w⟩)

/-- For genus one the shorter extension is supplied by the normalized
short cubic, with no input on compactness or lifting of the curve. -/
theorem elliptic_irreducible_extension (i : Fin 1 ↪ Fin n)
    (F : StableMarkedCurveFamily k 1 n) [IrreducibleSpace ↥F.prestable.curve] :
    (∃ D : StableMarkedCurveFamily S 1 n, Nonempty (F ⟶ cartesianStableFamily D η)) ∨
      residual_marks V L i F :=
  positive_irreducible_extension (by decide) i F (elliptic_valuative V L)

/-- In higher genus the only extension input concerns unmarked curves. -/
theorem higher_irreducible_extension (hg : 2 ≤ g) (i : Fin 1 ↪ Fin n)
    (F : StableMarkedCurveFamily k g n) [IrreducibleSpace ↥F.prestable.curve]
    (h : Extension g 0 V L) :
    (∃ D : StableMarkedCurveFamily S g n, Nonempty (F ⟶ cartesianStableFamily D η)) ∨
      residual_marks V L i F :=
  positive_irreducible_extension (by omega) i F (one_mark_extension (by omega) h)

end WP.AlgebraicGeometry.MarkedCurves.StableReal
