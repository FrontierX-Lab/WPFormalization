import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedFramePull
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedLogarithmicFactor

/-! The unit that relates a chart parameter with a chosen cotangent frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.SectionConormal

namespace Sections

variable {S : Scheme.{0}} {M : S.Modules} (x : unit S ≅ M)
    (V : Γ(M, ⊤) ≃ₗ[Γ(S, ⊤)] Γ(S, ⊤))

theorem generator_unit : IsUnit (V (x.hom.app ⊤ (1 : Γ(S, ⊤)))) := by
  let z := V.symm 1
  have hz : V z = 1 := V.apply_symm_apply _
  have h := coefficient_section x V z
  refine isUnit_iff_exists_inv.mpr ⟨x.inv.app ⊤ z,?_⟩
  exact (mul_comm _ _).trans (h.symm.trans hz)

def vectorUnit {R : Type} [CommRing R] {P : (Spec (CommRingCat.of R)).Modules}
    (u : unit (Spec (CommRingCat.of R)) ≅ P)
    (A : Γ(P, ⊤) ≃ₗ[Γ(Spec (CommRingCat.of R), ⊤)] Γ(Spec (CommRingCat.of R), ⊤)) :
    Rˣ :=
  ((generator_unit u A).map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom).unit

end Sections

namespace Fresh

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))

namespace Chart

variable {F h} (c : Chart F h)

local notation "S" => Spec (CommRingCat.of R)
local notation "Ψ" => markedCotangent F (Fin.last n)

def psiUnit (r : unit S ≅ Ψ) : Rˣ :=
  Sections.vectorUnit (P := markedCotangent F (Fin.last n)) r c.psiFrame

theorem psiUnit_value (r : unit S ≅ Ψ) :
    (c.psiUnit r : R) = c.psiRead (r.hom.app ⊤ (1 : Γ(S, ⊤))) := rfl

end Chart

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
