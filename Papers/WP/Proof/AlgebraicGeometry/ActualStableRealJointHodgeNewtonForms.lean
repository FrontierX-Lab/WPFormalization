import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeCayley
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePairProduct

/-! The rank-four Newton recurrence for the complex matrix of curvature two-forms. -/

noncomputable section
set_option autoImplicit false

open Matrix ExteriorAlgebra

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.RankFour


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem central {a : ComplexForms V} (ha : a ∈ ⋀[ℂ]^2 (V →L[ℝ] ℂ)) :
    a ∈ Subalgebra.center ℂ (ComplexForms V) := by
  rw [← ιMulti_span_fixedDegree] at ha
  refine Submodule.span_induction (p := fun b _ =>
    b ∈ Subalgebra.center ℂ (ComplexForms V)) ?_ ?_ ?_ ?_ ha
  · rintro b ⟨f,rfl⟩
    rw [Subalgebra.mem_center_iff]
    intro b
    induction b using ExteriorAlgebra.induction with
    | algebraMap c => exact Algebra.commutes _ _
    | ι x => simp only [ι_mul_ιMulti_anticomm,neg_one_sq,one_smul]
    | mul x y hx hy => rw [mul_assoc,hy,← mul_assoc,hx,mul_assoc]
    | add x y hx hy => rw [add_mul,hx,hy,mul_add]
  · exact zero_mem _
  · exact fun _ _ _ _ hx hy => add_mem hx hy
  · exact fun c _ _ hx => Subalgebra.smul_mem _ hx c

private theorem map_trace_nine {R T : Type} [CommRing R] [Ring T]
    (B : Matrix (Fin 4) (Fin 4) R) (f : R →+* T)
    (A : Matrix (Fin 4) (Fin 4) T) (hf : f.mapMatrix B = A) :
    24 * (A^9).trace =
      24 * (A^2).trace * (A^7).trace -
      12 * ((A^2).trace^2 - (A^4).trace) * (A^5).trace +
      4 * ((A^2).trace^3 - 3 * (A^2).trace * (A^4).trace + 2 * (A^6).trace) * (A^3).trace -
      ((A^2).trace^4 - 6 * (A^2).trace^2 * (A^4).trace + 3 * (A^4).trace^2 +
        8 * (A^2).trace * (A^6).trace - 6 * (A^8).trace) * A.trace := by
  have ht (n : ℕ) : f ((B ^ n).trace) = (A ^ n).trace := by
    rw [AddMonoidHom.map_trace,← RingHom.mapMatrix_apply,map_pow,hf]
  have ht₁ : f B.trace = A.trace := by rw [AddMonoidHom.map_trace,← RingHom.mapMatrix_apply,hf]
  have he := congrArg f (trace_nine B)
  simp only [map_mul,map_add,map_sub,map_ofNat,map_pow,ht,ht₁] at he
  exact he

variable (A : Matrix (Fin 4) (Fin 4) (ComplexForms V))

theorem trace_nine_forms (h : ∀ i j, A i j ∈ ⋀[ℂ]^2 (V →L[ℝ] ℂ)) :
    24 * (A^9).trace =
      24 * (A^2).trace * (A^7).trace -
      12 * ((A^2).trace^2 - (A^4).trace) * (A^5).trace +
      4 * ((A^2).trace^3 - 3 * (A^2).trace * (A^4).trace + 2 * (A^6).trace) * (A^3).trace -
      ((A^2).trace^4 - 6 * (A^2).trace^2 * (A^4).trace + 3 * (A^4).trace^2 +
        8 * (A^2).trace * (A^6).trace - 6 * (A^8).trace) * A.trace := by
  let S := Subalgebra.center ℂ (ComplexForms V)
  let B : Matrix (Fin 4) (Fin 4) S := Matrix.of fun i j => ⟨A i j,central (h i j)⟩
  let f : S →+* ComplexForms V := S.val.toRingHom
  have hf : f.mapMatrix B = A := rfl
  exact map_trace_nine B f A hf

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.RankFour
