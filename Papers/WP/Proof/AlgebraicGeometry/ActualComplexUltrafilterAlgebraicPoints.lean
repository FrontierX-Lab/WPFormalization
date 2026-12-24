import Papers.WP.Proof.AlgebraicGeometry.ActualComplexUltrafilterClosed

/-! A complex point for every germ point of an affine finite type scheme, modulo the filter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra

variable {I : Type} (l : Ultrafilter I)


open MvPolynomial
variable {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]

def piMap : (I → ℂ) →ₐ[ℂ] FieldOf l where
  toRingHom := Germ.coeRingHom (l : Filter I)
  commutes' _ := rfl

theorem realize (f : A →ₐ[ℂ] FieldOf l) :
    ∃ a : I → (A →ₐ[ℂ] ℂ), ∀ x, ((fun i => a i x) : FieldOf l) = f x := by
  classical
  have : Algebra.FinitePresentation ℂ A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨n, q, hq, s, hs⟩ := Algebra.FinitePresentation.out (R := ℂ) (A := A)
  choose t ht using fun j : Fin n => quotient_surjective l (f (q (MvPolynomial.X j)))
  let b : MvPolynomial (Fin n) ℂ →ₐ[ℂ] (I → ℂ) := aeval t
  have hb : (piMap l).comp b = f.comp q := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, show b (MvPolynomial.X j) = t j from aeval_X _ _]
    exact ht j
  have h (p) : (↑(b p) : FieldOf l) = f (q p) :=
    DFunLike.congr_fun hb p
  let u (i : I) := (Pi.evalAlgHom ℂ (fun _ : I => ℂ) i).comp b
  have hu : ∀ᶠ i in (l : Filter I), RingHom.ker q.toRingHom ≤ RingHom.ker (u i).toRingHom := by
    have hk : ∀ᶠ i in (l : Filter I), ∀ p ∈ (s : Set _), b p i = 0 := by
      apply (eventually_all_finite s.finite_toSet).mpr
      intro p hp
      have hp' : q p = 0 := RingHom.mem_ker.mp
        (show p ∈ RingHom.ker q.toRingHom from hs ▸ Submodule.subset_span hp)
      apply Germ.coe_eq.mp
      exact (h p).trans ((congrArg f hp').trans ((map_zero f).trans Germ.coe_zero.symm))
    filter_upwards [hk] with i hi
    rw [← hs]
    exact Submodule.span_le.mpr fun p hp => RingHom.mem_ker.mpr (hi p hp)
  obtain ⟨i₀,h₀⟩ := hu.exists
  let a := fun i => if hi : RingHom.ker q.toRingHom ≤ RingHom.ker (u i).toRingHom then
    AlgHom.liftOfSurjective q hq (u i) hi else AlgHom.liftOfSurjective q hq (u i₀) h₀
  refine ⟨a, fun x => ?_⟩
  obtain ⟨p, rfl⟩ := hq x
  refine Eq.trans (Germ.coe_eq.mpr ?_) (h p)
  filter_upwards [hu] with i hi
  simp only [a, dite_eq_left hi, AlgHom.liftOfSurjective_apply]
  rfl

theorem eventual_eq (a b : I → (A →ₐ[ℂ] ℂ))
    (h : ∀ x, ((fun i => a i x) : FieldOf l) = ((fun i => b i x) : FieldOf l)) :
    a =ᶠ[(l : Filter I)] b := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  have e : ∀ᶠ i in (l : Filter I), ∀ x ∈ (s : Set _), a i x = b i x :=
    (eventually_all_finite s.finite_toSet).mpr fun x _ => Germ.coe_eq.mp (h x)
  filter_upwards [e] with i hi
  exact AlgHom.ext_of_adjoin_eq_top hs fun x hx => hi x hx


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra
