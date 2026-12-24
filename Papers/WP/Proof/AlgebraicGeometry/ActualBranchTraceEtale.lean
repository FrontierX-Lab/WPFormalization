import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceRemovePowers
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

theorem etale_away [Algebra.FormallyUnramified R B] : Clears R (1 : B) := by
  classical
  let b := Free.chooseBasis R B
  have hu : IsUnit (Algebra.discr R b) := by
    by_contra hn
    obtain ⟨I,hI,h⟩ := Ideal.exists_le_maximal _
      (mt Ideal.span_singleton_eq_top.mp hn)
    let _ := Ideal.Quotient.field I
    let _ : CharZero (R ⧸ I) :=
      charZero_of_injective_ringHom ((algebraMap R (R ⧸ I)).comp (algebraMap ℚ R)).injective
    let _ : IsReduced ((R ⧸ I) ⊗[R] B) :=
      Algebra.FormallyUnramified.isReduced_of_field (R ⧸ I) _
    have hz : algebraMap R (R ⧸ I) (Algebra.discr R b) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (h (Ideal.subset_span (Set.mem_singleton _)))
    rw [actualFiniteFree_discr_baseChange] at hz
    exact actualFiniteFreeReduced_discr_ne_zero (b.baseChange (R ⧸ I)) hz
  let M := LinearMap.toMatrix b b.dualBasis (Algebra.traceForm R B)
  have hm : M = Algebra.traceMatrix R b := by
    ext i j
    dsimp only [M]
    rw [LinearMap.toMatrix_apply,Basis.dualBasis_repr,Algebra.traceMatrix_apply,
      Algebra.traceForm_apply,Algebra.traceForm_apply,mul_comm]
  have hs : Surjective M.mulVec := by
    rw [Matrix.mulVec_surjective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,hm]
    exact hu
  intro f
  obtain ⟨v,hv⟩ := hs (b.dualBasis.equivFun f)
  obtain ⟨x,rfl⟩ := b.equivFun.surjective v
  have he : M.mulVec (b.equivFun x) =
      b.dualBasis.equivFun (Algebra.traceForm R B x) := LinearMap.toMatrix_mulVec_repr _ _ _ _
  have h := b.dualBasis.equivFun.injective (he.symm.trans hv)
  exact ⟨x,fun y => by rw [one_mul,← Algebra.traceForm_apply,h]⟩

theorem smooth_generic [IsDomain R] [IsDedekindDomain B] (d : R) (hd : d ≠ 0)
    [Algebra.FormallyUnramified (Localization.Away d) (Localization.Away d ⊗[R] B)] :
    Clears R (algebraMap R B d) := by
  apply away_bound hd
  exact etale_away

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
