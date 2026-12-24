import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveMark

/-! Genuine homogeneous coordinate fractions on an affine chart of the short cubic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open HomogeneousLocalization MvPolynomial
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type*) [CommRing R] (A B : R) (j : Fin 3)

/-- The actual fraction `X_i / X_j` in the `j`-th standard affine chart. -/
def chartCoordinate (i : Fin 3) : chartRing R A B j :=
  Away.mk (grading R A B) (variableClass_degree_one R A B j) 1 (variableClass R A B i)
    (by simpa using variableClass_degree_one R A B i)

private abbrev chartLocalization := Localization.Away (variableClass R A B j)
private def chartValue : chartRing R A B j →+* chartLocalization R A B j := algebraMap _ _
private def chartInverse : chartLocalization R A B j :=
  Localization.mk 1 ⟨variableClass R A B j, Submonoid.mem_powers _⟩
private def localVariable (i : Fin 3) : chartLocalization R A B j :=
  algebraMap (CoordinateRing R A B) (chartLocalization R A B j) (variableClass R A B i)
private def localGround : R →+* chartLocalization R A B j :=
  (algebraMap (CoordinateRing R A B) (chartLocalization R A B j)).comp (algebraMap R (CoordinateRing R A B))

private theorem chartValue_coordinate (i : Fin 3) :
    chartValue R A B j (chartCoordinate R A B j i) = chartInverse R A B j * localVariable R A B j i := by
  change Localization.mk (variableClass R A B i) ⟨variableClass R A B j ^ 1, _⟩ =
    Localization.mk 1 ⟨variableClass R A B j, _⟩ * Localization.mk (variableClass R A B i) 1
  rw [Localization.mk_mul]
  simp

@[simp] theorem chartCoordinate_self : chartCoordinate R A B j j = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_one]
  change chartValue R A B j (chartCoordinate R A B j j) = 1
  rw [chartValue_coordinate]
  change Localization.mk 1 ⟨variableClass R A B j, _⟩ *
    algebraMap (CoordinateRing R A B) (chartLocalization R A B j) (variableClass R A B j) = 1
  rw [Localization.mk_eq_mk']
  exact (mul_comm _ _).trans
    (IsLocalization.Away.mul_invSelf (S := chartLocalization R A B j) (variableClass R A B j))

/-- Substitution of the original homogeneous fractions into a polynomial. -/
def chartEval : Ambient R →+* chartRing R A B j := eval₂Hom (chartGround R A B j) (chartCoordinate R A B j)

private theorem homogeneous_eval_scale {S : Type*} [CommRing S] (f : R →+* S) (v : Fin 3 → S)
    (u : S) {p : Ambient R} {n : ℕ} (hp : p.IsHomogeneous n) :
    p.eval₂ f (fun i => u * v i) = u ^ n * p.eval₂ f v := by
  classical
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hn : ∑ i, d i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hd)
  simp only [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hn]
  ring

private theorem local_eval (p : Ambient R) :
    p.eval₂ (localGround R A B j) (localVariable R A B j) =
      algebraMap (CoordinateRing R A B) (chartLocalization R A B j) (Ideal.Quotient.mk (equationIdeal R A B) p) := by
  have h : MvPolynomial.aeval (variableClass R A B) = Ideal.Quotient.mkₐ R (equationIdeal R A B) := by
    apply MvPolynomial.algHom_ext
    intro i
    exact MvPolynomial.aeval_X _ i
  have he := MvPolynomial.eval₂_comp_left (algebraMap (CoordinateRing R A B) (chartLocalization R A B j))
    (algebraMap R (CoordinateRing R A B)) (variableClass R A B) p
  change algebraMap (CoordinateRing R A B) (chartLocalization R A B j)
    (p.eval₂ (algebraMap R (CoordinateRing R A B)) (variableClass R A B)) =
      p.eval₂ (localGround R A B j) (localVariable R A B j) at he
  rw [← he]
  change algebraMap _ _ (MvPolynomial.aeval (variableClass R A B) p) = _
  rw [h]
  rfl

/-- Homogeneous evaluation gives the original quotient numerator
divided by a power of the actual chart coordinate. -/
theorem chartEval_homogeneous {p : Ambient R} {n : ℕ} (hp : p.IsHomogeneous n) :
    chartEval R A B j p = Away.mk (grading R A B) (variableClass_degree_one R A B j) n
      (Ideal.Quotient.mk (equationIdeal R A B) p) (by exact ⟨p, by simpa using hp, rfl⟩) := by
  apply HomogeneousLocalization.val_injective
  change (chartValue R A B j) (p.eval₂ (chartGround R A B j) (chartCoordinate R A B j)) = _
  rw [MvPolynomial.eval₂_comp_left]
  have hg : (chartValue R A B j).comp (chartGround R A B j) = localGround R A B j := rfl
  simp only [hg, Function.comp_def, chartValue_coordinate]
  rw [homogeneous_eval_scale _ _ _ _ hp, local_eval]
  change (Localization.mk 1 ⟨variableClass R A B j, _⟩ : chartLocalization R A B j) ^ n *
    Localization.mk (Ideal.Quotient.mk (equationIdeal R A B) p) 1 =
      Localization.mk (Ideal.Quotient.mk (equationIdeal R A B) p) ⟨variableClass R A B j ^ n, _⟩
  rw [Localization.mk_pow, Localization.mk_mul]
  simp

theorem chartEval_surjective : Function.Surjective (chartEval R A B j) := by
  intro a
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective (grading R A B) (variableClass_degree_one R A B j) a
  have hb' : b ∈ grading R A B n := by simpa using hb
  obtain ⟨p, hp, hpb⟩ := hb'
  change Ideal.Quotient.mk (equationIdeal R A B) p = b at hpb
  subst b
  exact ⟨p, chartEval_homogeneous R A B j hp⟩

@[simp] theorem chartEval_C (r : R) : chartEval R A B j (C r) = chartGround R A B j r :=
  eval₂Hom_C _ _ _

@[simp] theorem chartEval_X (i : Fin 3) : chartEval R A B j (X i) = chartCoordinate R A B j i :=
  eval₂Hom_X' _ _ _

theorem chartEval_equation : chartEval R A B j (equation R A B) = 0 := by
  have he : Ideal.Quotient.mk (equationIdeal R A B) (equation R A B) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [chartEval_homogeneous R A B j (equation_homogeneous R A B)]
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, val_zero, he, Localization.mk_zero]

section Dehomogeneous

variable {S : Type*} [CommRing S] (f : R →+* S) (v : Fin 3 → S)
  (hv : v j = 1) (hEq : eval₂Hom f v (equation R A B) = 0)

private def evaluateQuotient : CoordinateRing R A B →+* S := by
  have h : equationIdeal R A B ≤ RingHom.ker (eval₂Hom f v) := by
    rw [equationIdeal, Ideal.span_le]
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact hEq
  exact Ideal.Quotient.lift (equationIdeal R A B) (eval₂Hom f v) (fun _ ha => h ha)

private theorem evaluateQuotient_variable (i : Fin 3) :
    evaluateQuotient R A B f v hEq (variableClass R A B i) = v i :=
  eval₂Hom_X' f v i

private def evaluateLocalization : chartLocalization R A B j →+* S :=
  Localization.awayLift (evaluateQuotient R A B f v hEq) (variableClass R A B j)
    (by rw [evaluateQuotient_variable, hv]; exact isUnit_one)

/-- Evaluation of the original normalized coordinates whenever the chosen
coordinate evaluates to one and the original cubic equation vanishes. -/
def chartDehomogenize : chartRing R A B j →+* S :=
  (evaluateLocalization R A B j f v hv hEq).comp (chartValue R A B j)

private theorem chartDehomogenize_mk (n : ℕ) (a : CoordinateRing R A B)
    (ha : a ∈ grading R A B (n • (1 : ℕ))) :
    chartDehomogenize R A B j f v hv hEq (Away.mk (grading R A B) (variableClass_degree_one R A B j) n a ha) =
      evaluateQuotient R A B f v hEq a := by
  let q := evaluateQuotient R A B f v hEq
  let x := variableClass R A B j
  have h : q x * (1 : S) = 1 := by rw [mul_one]; exact (evaluateQuotient_variable R A B f v hEq j).trans hv
  change evaluateLocalization R A B j f v hv hEq (Localization.mk a ⟨x ^ n, n, rfl⟩) = q a
  unfold evaluateLocalization
  simpa only [one_pow, mul_one] using Localization.awayLift_mk q x a 1 h n

theorem chartDehomogenize_coordinate (i : Fin 3) :
    chartDehomogenize R A B j f v hv hEq (chartCoordinate R A B j i) = v i :=
  (chartDehomogenize_mk R A B j f v hv hEq 1 _ _).trans (evaluateQuotient_variable R A B f v hEq i)

theorem chartDehomogenize_ground (r : R) :
    chartDehomogenize R A B j f v hv hEq (chartGround R A B j r) = f r := by
  change chartDehomogenize R A B j f v hv hEq (Away.mk (grading R A B) (variableClass_degree_one R A B j) 0
    (algebraMap R (CoordinateRing R A B) r) (SetLike.algebraMap_mem_graded (grading R A B) r)) = f r
  rw [chartDehomogenize_mk]
  exact eval₂Hom_C f v r

theorem chartDehomogenize_comp_chartEval :
    (chartDehomogenize R A B j f v hv hEq).comp (chartEval R A B j) = eval₂Hom f v := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, chartEval_C, chartDehomogenize_ground, eval₂Hom_C]
  · intro i
    rw [RingHom.comp_apply, chartEval_X, chartDehomogenize_coordinate, eval₂Hom_X']

/-- A concrete dehomogenized chart presentation is an isomorphism when
the original fractions realize its generators and relations. -/
def chartPresentation (back : S →+* chartRing R A B j)
    (hGround : back.comp f = chartGround R A B j)
    (hVariables : ∀ i, back (v i) = chartCoordinate R A B j i)
    (hSurj : Function.Surjective (eval₂Hom f v)) : chartRing R A B j ≃+* S := by
  let forward := chartDehomogenize R A B j f v hv hEq
  have hBack : back.comp (eval₂Hom f v) = chartEval R A B j := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simpa only [RingHom.comp_apply, eval₂Hom_C, chartEval_C] using RingHom.congr_fun hGround r
    · intro i
      simp only [RingHom.comp_apply, eval₂Hom_X', chartEval_X, hVariables]
  have hForward := chartDehomogenize_comp_chartEval R A B j f v hv hEq
  refine RingEquiv.ofRingHom forward back ?_ ?_
  · apply RingHom.ext
    intro s
    obtain ⟨p, rfl⟩ := hSurj s
    change forward (back (eval₂Hom f v p)) = eval₂Hom f v p
    rw [show back (eval₂Hom f v p) = chartEval R A B j p from RingHom.congr_fun hBack p]
    exact RingHom.congr_fun hForward p
  · apply RingHom.ext
    intro a
    obtain ⟨p, rfl⟩ := chartEval_surjective R A B j a
    change back (forward (chartEval R A B j p)) = chartEval R A B j p
    rw [show forward (chartEval R A B j p) = eval₂Hom f v p from RingHom.congr_fun hForward p]
    exact RingHom.congr_fun hBack p

end Dehomogeneous

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
