import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRelativeLogPower
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFiniteProjectionArbitraryLocal

/-! Degree two is uniform on arbitrary local complex algebras. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.RelativeP1 WP.AlgebraicGeometry.AffineH1
open scoped WP.Geometry.RelativeP1

namespace RelativePower

variable {R T : Type} [CommRing R] [CommRing T] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

theorem complex_zero [IsLocalRing R] [Algebra ℂ R]
    (hr : 2 < 2 * g + n) (d : ℕ) (hd : 2 ≤ d) :
    Subsingleton (actualNativeAffineModuleCohomology (q F) (power F A d) 1) := by
  let : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  obtain ⟨T,hT,b,hFlat,ρ,f,hFinite,hf⟩ := actualStableFiniteProjectionAfterLocalCover F
  let _ : IsLocalRing T := hT
  let _ : Algebra R T := (Spec.preimage b).hom.toAlgebra
  let _ : Module.FaithfullyFlat R T := hFlat
  have hb : Spec.algebraMap R T = b := Spec.map_preimage b
  let _ : CharZero (IsLocalRing.ResidueField T) :=
    charZero_of_injective_ringHom (((algebraMap T (IsLocalRing.ResidueField T)).comp
      (algebraMap R T)).comp (algebraMap ℚ R)).injective
  have hp : ∃ e : pullback (q F) (Spec.algebraMap R T) ⟶ Line ℚ T ρ,
      IsFinite e ∧ e ≫ toBase ℚ T ρ = pullback.snd (q F) (Spec.algebraMap R T) := by
    rw [hb]
    exact ⟨f,hFinite,hf⟩
  obtain ⟨e,he,he'⟩ := hp
  exact zero_of_cover F A e he' hr d hd

end RelativePower

end WP.AlgebraicGeometry.MarkedCurves.Deligne
