import Papers.WP.Proof.AlgebraicGeometry.ActualFiveMarkedThreeOpenFibre

/-! The affine two-parameter family at a three-component rational curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry.MarkedCurves.FiveChart

variable (K : Type) [Field K]


theorem valid_origin : Valid (fun _ : Fin 2 => (0 : K)) := by simp [Valid]

variable {L : Type} [Field L] (r : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))

def zeroMap : Ring K →+* L :=
  evaluate K (Spec.preimage r).hom _ (valid_origin L)

def origin : Spec (CommRingCat.of L) ⟶ Parameter K := Spec.map (CommRingCat.ofHom (zeroMap K r))

@[reassoc]
theorem origin_ground : origin K r ≫ ground K = r := by
  rw [origin, zeroMap, ground, ← Spec.map_comp, ← CommRingCat.ofHom_comp, evaluate_ground]
  exact Spec.map_preimage _

theorem origin_mem (i : Fin 2) (t : Spec (CommRingCat.of L)) :
    BaseChange.scalarValue K (Ring K) (polynomial K i) ∈ (origin K r t).asIdeal := by
  rw [parameter_eq]
  change zeroMap K r (coord K i) ∈ t.asIdeal
  rw [zeroMap, evaluate_coord]
  exact t.asIdeal.zero_mem

/-- The fibre of the ordered five-point model at the origin has exactly three
components, over every algebraically closed extension of the ground field. -/
theorem origin_three [IsAlgClosed L] :
    Nat.card (IrreducibleComponent (pullback (family K).prestable.projection (origin K r))) =
      3 := by
  have := (actual_prestable_fibre_finite_componentOverlaps
    ((family K).prestable.geometricFibres L (origin K r))).1
  refine le_antisymm (SelectedChart.three_for_five (family K) L (origin K r)) ?_
  let e := (coefficient K 1).trans (coefficient K 0).symm
  have : Finite (IrreducibleComponent
      (pullback (ConicContraction.projection K (Ring K) (polynomial K 0) (polynomial K 1) e)
        (origin K r))) := this
  exact ConicContraction.three_lower K (Ring K) (polynomial K 0) (polynomial K 1) e (origin K r)
    (origin_mem K r 0) (origin_mem K r 1)

variable {S : Scheme.{0}} (D : StableMarkedCurveFamily S 0 5)
    (y : Spec (CommRingCat.of L) ⟶ S)

/-- The affine family and its finite collection of label permutations cover
every geometric point with three irreducible components. -/
theorem origin_classification [IsAlgClosed L]
    (hc : Nat.card (IrreducibleComponent (pullback D.prestable.projection y)) = 3) :
    ∃ π : Equiv.Perm (Fin 5), Nonempty (cartesianStableFamily D y ⟶
      cartesianStableFamily (relabelStableFamily (family K) π) (origin K r)) := by
  have := actualPointedPrestableGeometricFibre_isReduced D.prestable y
  have := actualPointedPrestableGeometricFibre_connectedSpace D.prestable y
  have := actualPointedPrestableGeometricFibre_isReduced (family K).prestable (origin K r)
  have := actualPointedPrestableGeometricFibre_connectedSpace (family K).prestable (origin K r)
  have := D.stable L y
  have := (family K).stable L (origin K r)
  obtain ⟨π, ⟨e⟩⟩ := RationalTree.Chain.comparison (D.prestable.geometricFibres L y)
    (actualPointedPrestableGeometricFibre_section D.prestable y) hc
    ((family K).prestable.geometricFibres L (origin K r))
    (actualPointedPrestableGeometricFibre_section (family K).prestable (origin K r))
    (origin_three K r)
  exact ⟨π, ⟨e.iso, e.hom_over, e.marks⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.FiveChart
