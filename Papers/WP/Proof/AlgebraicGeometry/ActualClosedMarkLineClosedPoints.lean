import Papers.WP.Proof.AlgebraicGeometry.ActualClosedMarkLineCover

/-! Closed points of each actual affine marking chart suffice to construct its line cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} (σ : Y ⟶ X) [IsClosedImmersion σ] (U : X.affineOpens)

private abbrev A := Γ(X, U.val)
private abbrev I := σ.ker.ideal U
private abbrev e := actualClosedMarkAffineQuotientIso σ U
private abbrev atPoint (p : Spec (CommRingCat.of (A U ⧸ I σ U))) : Y := (e σ U).inv p |>.val

/-- Affine line neighbourhoods of the closed points in the actual marking
quotient already cover all points of that affine marking chart. -/
theorem actualClosedMarkLine_coverOfAffineClosedPoints
    (cover : ∀ p : PrimeSpectrum (A U ⧸ I σ U), p.asIdeal.IsMaximal →
      ∃ V : X.affineOpens, V ≤ U ∧ σ (atPoint σ U p) ∈ V.val ∧
        Nonempty (IdealDualCoefficientCokernel (I σ V) ≃ₗ[A V ⧸ I σ V] A V ⧸ I σ V))
    (y : Y) (hy : σ y ∈ U.val) :
    ∃ V : X.affineOpens, V ≤ U ∧ σ y ∈ V.val ∧
      Nonempty (IdealDualCoefficientCokernel (I σ V) ≃ₗ[A V ⧸ I σ V] A V ⧸ I σ V) := by
  let p : PrimeSpectrum (A U ⧸ I σ U) := (e σ U).hom ⟨y, hy⟩
  obtain ⟨J, hJ, hLe⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  let q : PrimeSpectrum (A U ⧸ I σ U) := ⟨J, hJ.isPrime⟩
  obtain ⟨V, hVU, hq, E⟩ := cover q hJ
  let g := (e σ U).inv ≫ (σ ⁻¹ᵁ U.val).ι ≫ σ
  have h := ((PrimeSpectrum.le_iff_specializes p q).mp hLe).map g.continuous
  have hp : g p = σ y := by
    change σ (((e σ U).inv ((e σ U).hom ⟨y, hy⟩)).val) = σ y
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    rfl
  have h' : g q ∈ V.val := hq
  exact ⟨V, hVU, hp ▸ (specializes_iff_forall_open.mp h (V.val : Set X) V.val.isOpen h'), E⟩

end WP.AlgebraicGeometry.MarkedCurves
