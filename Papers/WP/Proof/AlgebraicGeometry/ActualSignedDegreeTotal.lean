import Papers.WP.Proof.AlgebraicGeometry.ActualSignedDegreeDifferential

/-! The orders of a canonical differential on a smooth curve sum to twice the genus minus two. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.SignedDegree

open Module LinearMap

open WP.AlgebraicGeometry.AffineH1 Opposite

variable {K : Type} [Field K] {X : Scheme.{0}} {m : ℕ}
    {F G : TopCat.Sheaf (ModuleCat.{0} K) X} {V : X.Opens} {U : Fin m → X.Opens}

open WP.Geometry WP.Geometry.ModuleHomSheaf WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1

variable [X.IsSeparated] {g : ℕ} {q : X ⟶ Spec (CommRingCat.of K)}
    (A : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)

namespace Differential

variable {A} {j : X} (D : Differential A j)

private def covering : Fin (D.size + 1) → X.Opens := Fin.cases (A j).originalOpen
  (fun i => (D.localExpression i).W)

private theorem covers : iSup D.covering = ⊤ := by
  apply top_unique
  intro x _
  apply TopologicalSpace.Opens.mem_iSup.mpr
  by_cases hx : x ∈ (A j).originalOpen
  · exact ⟨0,hx⟩
  let k := D.point.symm ⟨x,hx⟩
  have he : (D.point k).val = x := congrArg Subtype.val (D.point.apply_symm_apply ⟨x,hx⟩)
  exact ⟨k.succ, he ▸ (D.localExpression k).mem⟩

private theorem affine (i : Fin (D.size + 1)) : IsAffineOpen (D.covering i) := by
  cases i using Fin.cases with
  | zero => exact (A j).originalOpen_isAffine
  | succ k => exact (D.localExpression k).affine

private theorem overlaps (i l : Fin (D.size + 1)) (h : i ≠ l) :
    D.covering i ⊓ D.covering l ≤ (A j).originalOpen := by
  cases i using Fin.cases with
  | zero => exact inf_le_left
  | succ i =>
    cases l using Fin.cases with
    | zero => exact inf_le_right
    | succ l =>
      intro y hy
      by_contra hy'
      have he : (D.point i).val = (D.point l).val :=
        ((D.localExpression i).single y hy.1 hy').symm.trans
          ((D.localExpression l).single y hy.2 hy')
      exact h (congrArg Fin.succ (D.point.injective (Subtype.ext he)))

/-- The actual orders of the meromorphic generator, including poles with
negative sign, compute the degree in all genera. -/
theorem total [IsAlgClosed K] [CharZero K] [IsIntegral X]
    (P : PrestableFieldFibre q g) :
    ∑ i, (D.localExpression i).order = 2 * (g : ℤ) - 2 := by
  let d : Fin (D.size + 1) → ℤ := Fin.cases 0 (fun i => (D.localExpression i).order)
  have L : ∀ i, Nonempty (((frame A j).symm).Presentation (D.covering i) (d i)) := by
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨regular A j⟩
    | succ i => exact ⟨(D.localExpression i).present⟩
  have h := canonical_degree A P (frame A j).symm D.covers D.affine D.overlaps
    d (fun i => (L i).some)
  rw [Fin.sum_univ_succ, show d 0 = 0 from rfl, zero_add] at h
  exact h

end Differential

end WP.AlgebraicGeometry.MarkedCurves.SignedDegree
