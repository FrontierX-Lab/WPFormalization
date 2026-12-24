import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedIsoScalar
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedPoleWeights
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassZChartLocalBasis

/-! Weighted marked cubic isomorphisms over the original global affine coefficient ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R : Type} [CommRing R] {A B A' B' : R}

private abbrev x := zChartAlgebraX A B
private abbrev y := zChartAlgebraY A B
private abbrev G := algebraMap R (zChartAlgebra A B)
private abbrev pull (e : MarkedCubicIso R A B A' B') := markedCubicIso_affineAlgEquiv R A B A' B' e

private theorem basisTerm_x (a : R) :
    zChartAlgebraBasisTerm A B 0 1 a = G (A := A) (B := B) a * x (A := A) (B := B) := by
  simp only [zChartAlgebraBasisTerm, Fin.val_zero, pow_zero, pow_one, map_mul, mul_one, G, x]
  rfl

private theorem basisTerm_y (a : R) :
    zChartAlgebraBasisTerm A B 1 0 a = G (A := A) (B := B) a * y (A := A) (B := B) := by
  simp only [zChartAlgebraBasisTerm, Fin.val_one, pow_zero, pow_one, mul_one, G, y]
  rfl

set_option maxHeartbeats 1400000 in
-- The vanishing of every other coefficient is detected on the original maximal localizations.
private theorem markedCubicIso_has_globalPureWeights [Nontrivial R]
    (e : MarkedCubicIso R A B A' B') (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R)) :
    ∃ s d : R, pull e (zChartAlgebraX A' B') = G s * x ∧
      pull e (zChartAlgebraY A' B') = G d * y := by
  have h (P : Ideal R) [P.IsMaximal] :
      let S := Localization.AtPrime P
      let f := algebraMap R S
      let l := zChartAlgebraScalarMap f A B
      ∃ a b : S,
        l (pull e (zChartAlgebraX A' B')) = zChartAlgebraBasisTerm (f A) (f B) 0 1 a ∧
        l (pull e (zChartAlgebraY A' B')) = zChartAlgebraBasisTerm (f A) (f B) 1 0 b := by
    let S := Localization.AtPrime P
    let f := algebraMap R S
    let eP := markedCubicIsoScalarChange (S := S) e
    have h₂P : IsUnit (2 : S) := by simpa only [map_ofNat] using h₂.map f
    have h₃P : IsUnit (3 : S) := by simpa only [map_ofNat] using h₃.map f
    obtain ⟨u, _, _, hX, hY⟩ := markedCubicIso_weight_of_localPoles eP h₂P h₃P
    have hNaturality := markedCubicIso_affineAlgEquiv_scalarChange (S := S) e
    have hNaturalityX := RingHom.congr_fun hNaturality (zChartAlgebraX A' B')
    have hNaturalityY := RingHom.congr_fun hNaturality (zChartAlgebraY A' B')
    change zChartAlgebraScalarMap f A B (pull e (zChartAlgebraX A' B')) =
      pull eP (zChartAlgebraScalarMap f A' B' (zChartAlgebraX A' B')) at hNaturalityX
    change zChartAlgebraScalarMap f A B (pull e (zChartAlgebraY A' B')) =
      pull eP (zChartAlgebraScalarMap f A' B' (zChartAlgebraY A' B')) at hNaturalityY
    rw [zChartAlgebraScalarMap_x] at hNaturalityX
    rw [zChartAlgebraScalarMap_y] at hNaturalityY
    exact ⟨(u : S) ^ 2, (u : S) ^ 3, hNaturalityX.trans (hX.trans (basisTerm_x _).symm),
      hNaturalityY.trans (hY.trans (basisTerm_y _).symm)⟩
  obtain ⟨s, hs⟩ := zChartAlgebra_eq_basisTerm_of_localized A B
    (pull e (zChartAlgebraX A' B')) 0 1
    (fun P _ => let ⟨s, _, hs, _⟩ := h P; ⟨s, hs⟩)
  obtain ⟨d, hd⟩ := zChartAlgebra_eq_basisTerm_of_localized A B
    (pull e (zChartAlgebraY A' B')) 1 0
    (fun P _ => let ⟨_, d, _, hd⟩ := h P; ⟨d, hd⟩)
  exact ⟨s, d, hs.trans (basisTerm_x s), hd.trans (basisTerm_y d)⟩

/-- Over the original affine base every actual marked cubic isomorphism
has a single global unit acting by weights on the coefficients and the affine coordinates. -/
theorem markedCubicIso_weight_overRing (e : MarkedCubicIso R A B A' B')
    (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R)) :
    let r := pull e
    ∃ u : Rˣ, A' = (u : R) ^ 4 * A ∧ B' = (u : R) ^ 6 * B ∧
      r (zChartAlgebraX A' B') = G ((u : R) ^ 2) * x ∧
      r (zChartAlgebraY A' B') = G ((u : R) ^ 3) * y := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · let : Subsingleton R := hR
    have hz : (0 : zChartAlgebra A B) = 1 := by
      simpa only [map_zero, map_one] using
        congrArg (G (A := A) (B := B)) (Subsingleton.elim (0 : R) 1)
    let : Subsingleton (zChartAlgebra A B) := subsingleton_of_zero_eq_one hz
    exact ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩
  let : Nontrivial R := hR
  obtain ⟨s, d, hs, hd⟩ := markedCubicIso_has_globalPureWeights e h₂ h₃
  obtain ⟨s', d', hs', hd'⟩ := markedCubicIso_has_globalPureWeights e.symm h₂ h₃
  have hX : pull e (zChartAlgebraX A' B') = G 0 + G s * x := by
    simpa only [map_zero, zero_add] using hs
  have hY : pull e (zChartAlgebraY A' B') = G 0 + G 0 * x + G d * y := by
    simpa only [map_zero, zero_mul, add_zero, zero_add] using hd
  have hX' : (pull e).symm (zChartAlgebraX A B) =
      algebraMap R (zChartAlgebra A' B') 0 +
        algebraMap R (zChartAlgebra A' B') s' * zChartAlgebraX A' B' := by
    have hh : pull e.symm = (pull e).symm := markedCubicIso_affineAlgEquiv_symm R A B A' B' e
    simpa only [hh, map_zero, zero_add] using hs'
  have hY' : (pull e).symm (zChartAlgebraY A B) =
      algebraMap R (zChartAlgebra A' B') 0 +
        algebraMap R (zChartAlgebra A' B') 0 * zChartAlgebraX A' B' +
        algebraMap R (zChartAlgebra A' B') d' * zChartAlgebraY A' B' := by
    have hh : pull e.symm = (pull e).symm := markedCubicIso_affineAlgEquiv_symm R A B A' B' e
    simpa only [hh, map_zero, zero_mul, add_zero, zero_add] using hd'
  obtain ⟨_, _, hS, hD⟩ := zChartAlgebra_inverse_shapes_leadingUnits (pull e) hX hY hX' hY'
  obtain ⟨u, _, hA, hB, hX, hY⟩ :=
    zChartAlgebra_unit_weight A B A' B' (pull e) h₂ h₃ hS hD hX hY
  exact ⟨u, hA, hB, hX, hY⟩

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
