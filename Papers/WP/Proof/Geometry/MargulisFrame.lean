import Papers.WP.Proof.Geometry.ParabolicPairTrace
import Papers.WP.Proof.Geometry.ConjugatedSLGroup
import Papers.WP.Proof.Geometry.HyperbolicPositiveLength

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology
open Set Filter

namespace WP.Geometry.HyperbolicMargulis
open HyperbolicModel HyperbolicModel.Axial
open HyperbolicCollar

def inFrame (P A : SL(2, ℝ)) : SL(2, ℝ) := P⁻¹ * A * P

theorem inFrame_mem (Γ : Subgroup SL(2, ℝ)) (P A : SL(2, ℝ)) (hA : A ∈ Γ) :
    inFrame P A ∈ conjugatedGroup Γ P := by
  change P*(P⁻¹*A*P)*P⁻¹ ∈ Γ
  convert hA using 1
  group

theorem trace_inFrame (P A : SL(2, ℝ)) : Matrix.trace (inFrame P A).val = Matrix.trace A.val := by
  simpa [inFrame] using trace_conjugate A P⁻¹

theorem inFrame_commutator (P A B : SL(2, ℝ)) :
    inFrame P A * inFrame P B * (inFrame P A)⁻¹ * (inFrame P B)⁻¹ =
      inFrame P (A*B*A⁻¹*B⁻¹) := by dsimp [inFrame]; group

theorem inFrame_neg (P A : SL(2, ℝ)) : inFrame P (-A) = -inFrame P A := by
  apply Subtype.ext
  change P⁻¹.val * (-A.val) * P.val = -(P⁻¹.val * A.val * P.val)
  rw [Matrix.mul_neg, Matrix.neg_mul]

theorem inFrame_conjugate (P A : SL(2, ℝ)) : inFrame P (P*A*P⁻¹)=A := by
  dsimp [inFrame]
  group

theorem commute_of_inFrame (P A B : SL(2, ℝ))
    (h : Commute (inFrame P A) (inFrame P B)) : Commute A B := by
  have hh := congrArg (fun g : SL(2, ℝ) => P*g*P⁻¹) h.eq
  show A*B=B*A
  convert hh using 1 <;> dsimp [inFrame] <;> group

theorem dist_I_inFrame (z : ℍ) (A : SL(2, ℝ)) :
    dist UpperHalfPlane.I (inFrame z.toSL2R A • UpperHalfPlane.I) = dist z (A • z) := by
  have h := (isometry_smul ℍ z.toSL2R).dist_eq UpperHalfPlane.I
    (inFrame z.toSL2R A • UpperHalfPlane.I)
  simpa only [inFrame, mul_smul, smul_inv_smul, UpperHalfPlane.toSL2R_smul_I] using h.symm

/-- Actual freeness supplies the trace inequalities for every original
or conjugated group element; no nonelliptic specification is assumed. -/
theorem abs_trace_ge_two_of_mem (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (A : SL(2, ℝ)) (hA : A ∈ Γ) : 2 ≤ |Matrix.trace A.val| :=
  FreeLoops.abs_trace_ge_two Γ ⟨A, hA⟩

end WP.Geometry.HyperbolicMargulis
