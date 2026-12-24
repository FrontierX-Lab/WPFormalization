import Papers.WP.Proof.AlgebraicGeometry.ActualPencilDirectSum

/-! Reading off one coefficient of a homogeneous piece. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {R S : Type} [CommRing R] [CommRing S]

namespace Table

local notation "P" => MvPolynomial Bool R

variable [Fintype ι] [DecidableEq ι] {o : ι} [Algebra ℂ R] (p : Coord d o →ₐ[ℂ] R)

local notation "π" => Carrier.coordinates (universal_good d o) (MvPolynomial.map p.toRingHom)

variable {n : ℕ}

def exponent (z : Monomial d n) : Bool →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (fun b => if b then n - (d z.val.1 + z.val.2) else z.val.2)

omit [Fintype ι] [DecidableEq ι] in
theorem exponent_total (z : Monomial d n) :
    d z.val.1 + exponent z false + exponent z true = n := by
  simp only [exponent, Finsupp.equivFunOnFinite_symm_apply_apply, Bool.false_eq_true, ↓reduceIte]
  have := z.property
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem exponent_injective {z w : Monomial d n} (hi : z.val.1 = w.val.1)
    (he : exponent z = exponent w) : z = w :=
  Monomial.ext (Prod.ext hi (show z.val.2 = w.val.2 from
    congrArg (fun e : Bool →₀ ℕ => e false) he))

theorem term_coord (z : Monomial d n) (x : R) (i : ι) :
    π (homogeneousTerm p z x) i = if z.val.1 = i then monomial (exponent z) x else 0 := by
  simp only [homogeneousTerm, LinearEquiv.apply_symm_apply]
  by_cases h : z.val.1 = i
  · rw [ite_eq_left h, ite_eq_left h.symm, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
      Fintype.prod_bool]
    simp only [exponent, Finsupp.equivFunOnFinite_symm_apply_apply, Bool.false_eq_true, ↓reduceIte]
    ac_rfl
  · simp [h, Ne.symm h]

theorem term_mem (z : Monomial d n) (x : R) : homogeneousTerm p z x ∈ grade p n := by
  rw [grade_iff]
  intro i
  simp only [homogeneousTerm, LinearEquiv.apply_symm_apply]
  split
  · next hi =>
      subst i
      exact Shift.term _ _ z.property
  · exact Shift.zero _ _

theorem sum_coeff (r : Monomial d n → R) (i : ι) (e : Bool →₀ ℕ) :
    (π (∑ z, homogeneousTerm p z (r z)) i).coeff e =
      ∑ z, if z.val.1 = i ∧ exponent z = e then r z else 0 := by
  rw [map_sum, Finset.sum_apply, coeff_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [term_coord]
  split <;> simp_all [coeff_monomial]

theorem extract (r : Monomial d n → R) (z : Monomial d n) :
    (π (∑ w, homogeneousTerm p w (r w)) z.val.1).coeff (exponent z) = r z := by
  rw [sum_coeff, Finset.sum_eq_single z]
  · simp
  · exact fun w _ hw => ite_eq_right fun h => hw (exponent_injective h.1 h.2)
  · simp

end Table

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
