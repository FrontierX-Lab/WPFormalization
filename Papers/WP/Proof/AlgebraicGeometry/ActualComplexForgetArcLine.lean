import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetArcLift

/-! Every analytic chart direction occurs as the first coefficient of a lifted formal line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Arc

open PencilSlice

def polynomial (z v : Model d) : MvPolynomial (Fin d) ℂ →ₐ[ℂ] R :=
  MvPolynomial.aeval (fun i => PowerSeries.C (z i) + PowerSeries.C (v i) * PowerSeries.X)

abbrev line (z v : Model d) : A ⟶ Space d := sp (polynomial z v).toRingHom

theorem line_center (z v : Model d) : o ≫ line z v = param z := by
  rw [o,line,← sp_comp]
  apply congrArg sp
  apply MvPolynomial.ringHom_ext
  · intro c
    change aug (polynomial z v (MvPolynomial.C c)) = MvPolynomial.eval z (MvPolynomial.C c)
    rw [MvPolynomial.eval_C]
    exact (congrArg aug ((polynomial z v).commutes c)).trans (PowerSeries.constantCoeff_C _)
  intro i
  change aug (polynomial z v (MvPolynomial.X i)) = MvPolynomial.eval z (MvPolynomial.X i)
  simp [polynomial,aug]

theorem line_base (z v : Model d) : line z v ≫ scalar d = pi := by
  rw [line,scalar,sp,← Spec.map_comp,← CommRingCat.ofHom_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (polynomial z v).commutes))

theorem first_line (z v : Model d) (i : Fin d) :
    (Spec.preimage (step ≫ line z v)).hom (MvPolynomial.X i) = (z i,v i) := by
  rw [step,line,← sp_comp,sp,Spec.preimage_map]
  change first (polynomial z v (MvPolynomial.X i)) = _
  simp only [polynomial,MvPolynomial.aeval_X]
  apply TrivSqZeroExt.ext
  · simp [first]
  simp [first,PowerSeries.coeff_C]

theorem chart {T : Scheme.{0}} {p : T ⟶ k} (C : LocalChart p d)
    (z v : Model d) (hz : z ∈ C.domain) :
    ∃ a : A ⟶ T, o ≫ a = C.point z ∧ a ≫ p = pi ∧ a ≫ C.projection = line z v := by
  let _ := C.etale
  obtain ⟨a,ha,he⟩ := lift C.projection (line z v) (C.point z)
    ((line_center z v).trans (C.section_eq z hz).symm)
  exact ⟨a,ha,by rw [← C.base,← Category.assoc,he,line_base],he⟩

end Arc

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
