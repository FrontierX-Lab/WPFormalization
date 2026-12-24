import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNormalizedSmooth

/-! Finite and smooth full normalization of the closed source above a basic open of the line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open Polynomial IsLocalRing

variable {K R B : Type} [Field K] [CharZero K] [CommRing R] [CommRing B]

omit [CharZero K] in
theorem principal_line_ring [Algebra K[X] R] (M : Submonoid K[X]) [IsLocalization M R] :
    IsPrincipalIdealRing R := by
  constructor
  intro I
  obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal (I.under K[X])
  change I.under K[X] = Ideal.span {g} at hg
  refine ⟨algebraMap K[X] R g, ?_⟩
  change I = Ideal.span {algebraMap K[X] R g}
  conv_lhs => rw [← IsLocalization.map_under M R I, hg, Ideal.map_span, Set.image_singleton]

variable [Algebra R B] [Algebra.HasGoingDown R B] [_root_.IsReduced B]

theorem generically_dominant_free [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R B] :
    Module.Free R B := by
  have : Module.IsTorsionFree R B := Module.isTorsionFree_iff_smul_eq_zero.mpr (by
    intro r b h
    by_cases hr : r = 0
    · exact Or.inl hr
    right
    have hb : b ∈ sInf (minimalPrimes B) := by
      apply Ideal.mem_sInf.mpr
      intro P hP
      have hs := under_minimal (A := R) hP
      have hu : P.under R ≤ ⊥ := hs.2 ⟨inferInstance, bot_le⟩ bot_le
      exact (hP.1.1.mem_or_mem (show algebraMap R B r * b ∈ P by
        rw [← Algebra.smul_def, h]; exact P.zero_mem)).resolve_left fun h' => hr (hu h')
    rw [show sInf (minimalPrimes B) = nilradical B from Ideal.sInf_minimalPrimes,
      nilradical_eq_zero] at hb
    exact hb)
  infer_instance

variable [Algebra K R] [Algebra K[X] R] [IsScalarTower K K[X] R]
    [Algebra K B] [IsScalarTower K R B] [Module.Finite R B]

include R in
theorem principal_normalization (d : K[X]) [IsLocalization.Away d R] (hd : d ≠ 0) :
    let C := integralClosure B (FractionRing B)
    let i := IsScalarTower.toAlgHom R B C
    Module.Free R B ∧ Module.Finite B C ∧ Module.Finite R C ∧ Module.Free R C ∧
      SmoothOfRelativeDimension 1 (Spec.algebraMap K C) ∧ Function.Injective i ∧
      ∃ t : R, t ≠ 0 ∧ ∀ c : C, t • c ∈ i.toLinearMap.range := by
  let C := integralClosure B (FractionRing B)
  have : IsDomain R := IsLocalization.Away.isDomain R hd
  have : IsPrincipalIdealRing R := principal_line_ring (Submonoid.powers d)
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap K R).injective
  have : Module.Free R B := generically_dominant_free
  obtain ⟨hf, hg, hi, ht⟩ := normalized_line_lattice (R := R) (B := B) (C := C)
  refine ⟨inferInstance, Module.Finite.of_restrictScalars_finite R B C, hf, hg, ?_, hi, ht⟩
  exact normalized_principal_smooth (R := R) (B := B) d hd

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
