import Papers.WP.Proof.AlgebraicGeometry.ActualValuationHomogeneousKernel

/-! A torsion-free finite type algebra over a valuation ring is finitely presented. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open MvPolynomial IsLocalRing

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
variable {σ : Type} [Finite σ]

local notation "P" => MvPolynomial σ V

variable {B : Type} [CommRing B] [Algebra V B]

omit [Finite σ] [IsDomain V] [ValuationRing V] in
theorem homogeneous_preimage (p : P) :
    ∃ (q : MvPolynomial (Option σ) V) (n : ℕ), q.IsHomogeneous n ∧
      aeval (R := V) (fun i : Option σ => i.elim (1 : P) X) q = p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 0, isHomogeneous_C _ _, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, n, ha, rfl⟩ := hp
    obtain ⟨b, m, hb, rfl⟩ := hq
    refine ⟨a * X none ^ m + X none ^ n * b, n + m,
      (ha.mul (isHomogeneous_X_pow _ _)).add ((isHomogeneous_X_pow _ _).mul hb), ?_⟩
    simp
  | mul_X p i hp =>
    obtain ⟨a, n, ha, rfl⟩ := hp
    exact ⟨a * X (some i), n + 1, ha.mul (isHomogeneous_X _ _), by simp⟩

theorem valuation_kernel_fg [Module.IsTorsionFree V B] (f : (P) →ₐ[V] B) :
    (RingHom.ker f.toRingHom).FG := by
  let g := aeval (R := V) (fun i : Option σ => i.elim (1 : P) X)
  let I := Ideal.span (homogeneousRelations (f.comp g))
  have he : I.map g.toRingHom = RingHom.ker f.toRingHom := by
    apply le_antisymm
    · exact Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr fun _ hx => hx.1)
    intro p hp
    obtain ⟨q, n, hq, he⟩ := homogeneous_preimage p
    change g q = p at he
    subst p
    exact Ideal.mem_map_of_mem g.toRingHom
      (show q ∈ I from Ideal.subset_span ⟨hp, n, hq⟩)
  rw [← he]
  exact Ideal.FG.map (homogeneous_kernel_fg (f.comp g)) _

theorem valuation_finite_presentation (V B : Type) [CommRing V] [IsDomain V]
    [ValuationRing V] [CommRing B] [Algebra V B] [Module.IsTorsionFree V B]
    [Algebra.FiniteType V B] : Algebra.FinitePresentation V B := by
  obtain ⟨_, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType V B)
  exact Algebra.FinitePresentation.of_surjective hf (valuation_kernel_fg f)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
