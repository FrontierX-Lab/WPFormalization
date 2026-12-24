import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothSectionFromClosedAffineBase

/-! Detecting an actual geometric open condition on the closed points of the original affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

/-- An open geometric condition holding on all maximal points of each actual
affine base chart holds at every point of the original scheme. -/
theorem actual_mem_open_of_closedAffineBase {X : Scheme.{0}} (U : X.Opens)
    (H : ∀ {R : CommRingCat.{0}} (v : Spec R ⟶ X) [IsOpenImmersion v]
      (x : Spec R), x.asIdeal.IsMaximal → v x ∈ U) (x : X) : x ∈ U := by
  obtain ⟨V, hV, hx, _⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens))
    (show x ∈ (⊤ : X.Opens) from trivial)
  let v := hV.fromSpec
  let y := hV.isoSpec.hom ⟨x, hx⟩
  have hxy : v y = x := by
    change (hV.isoSpec.hom ≫ hV.fromSpec) ⟨x, hx⟩ = _
    rw [hV.isoSpec_hom_fromSpec]
    rfl
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal y.asIdeal y.isPrime.ne_top
  let m : Spec Γ(X, V) := ⟨M, hM.isPrime⟩
  have hSpec : y ⤳ m := (PrimeSpectrum.le_iff_specializes y m).mp hle
  exact hxy ▸ (hSpec.map v.continuous).mem_open U.isOpen (H v m hM)

end WP.AlgebraicGeometry.MarkedCurves
