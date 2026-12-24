import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceGeometricPoint
/-! Divisibility of trace functionals on a normal affine curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Free R B]

theorem division {A : Type} [CommRing A] [IsDedekindDomain A] (d x : A) (hd : d ≠ 0)
    (h : ∀ P : Ideal A, P.IsMaximal → d ∈ P → ∀ s y, d * s = x * y → s ∈ P) :
    d ∣ x := by
  rw [← Ideal.mem_span_singleton]
  apply Ideal.mem_of_localization_maximal
  intro P hP
  let L := Localization.AtPrime P
  let j := algebraMap A L
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  change j d ∣ j x
  by_cases hp : d ∈ P
  · have np : P ≠ ⊥ := fun e => hd (Ideal.mem_bot.mp (e ▸ hp))
    let _ : IsDiscreteValuationRing L :=
      (isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mp
        (inferInstance : IsDedekindDomain A)).2 P np inferInstance
    rcases ValuationRing.dvd_total (j d) (j x) with hh | ⟨u,hu⟩
    · exact hh
    obtain ⟨⟨y,s⟩,e⟩ := IsLocalization.surj P.primeCompl u
    have hinj : Injective j := IsLocalization.injective L P.primeCompl_le_nonZeroDivisors
    exfalso
    apply s.property
    refine h P hP hp s y (hinj ?_)
    rw [map_mul,map_mul,hu,mul_assoc]
    exact congrArg (j x * ·) e
  · exact ((IsLocalization.AtPrime.isUnit_to_map_iff L P d).mpr hp).dvd

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
