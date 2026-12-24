import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceEtale
/-! Divisibility of trace functionals on a normal affine curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Free R B]
variable [Algebra ℚ R]
variable [IsDomain R] [IsDedekindDomain B]

theorem node_generic (d : R) (hd : d ≠ 0)
    [Algebra.FormallyUnramified (Localization.Away d) (Localization.Away d ⊗[R] B)]
    (q : B) (hq : q ^ 2 = algebraMap R B d)
    (hr : (Ideal.span {q} : Ideal B).IsRadical) : Clears R q := by
  intro f
  obtain ⟨x,hx⟩ := smooth_generic (B := B) d hd f
  have h (b : B) : Algebra.trace R B (x * b) = d * f b := by
    rw [hx, ← Algebra.smul_def, map_smul, smul_eq_mul]
  have hp : x ∈ (Ideal.span {q} : Ideal B).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro P hP
    have hs : q ∈ P := hP.1 (Ideal.subset_span (Set.mem_singleton _))
    have hm : algebraMap R B d ∈ P := by
      rw [← hq,sq]
      exact P.mul_mem_left _ hs
    have hn : algebraMap R B d ≠ 0 := by
      simpa using (FaithfulSMul.algebraMap_injective R B).ne hd
    let _ : P.IsMaximal := hP.2.isMaximal (by rintro rfl; exact hn (Ideal.mem_bot.mp hm))
    exact trace_mem x (fun b => ⟨f b,h b⟩) P hm
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (hr hp)
  refine ⟨y,fun z => mul_left_cancel₀ hd ?_⟩
  rw [← h,hy, mul_mul_mul_comm, ← sq, hq, ← Algebra.smul_def,
    map_smul, smul_eq_mul]

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
