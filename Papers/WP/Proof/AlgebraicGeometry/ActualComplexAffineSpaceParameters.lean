import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAffineAnalyticChart

/-! The complex points of affine space with their holomorphic coordinates. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {S T : Scheme.{0}}


local notation "ground" => Spec (CommRingCat.of ℂ)
variable {d : ℕ}

abbrev Model (d : ℕ) := Fin d → ℂ
abbrev Poly (d : ℕ) := CommRingCat.of (MvPolynomial (Fin d) ℂ)
abbrev Space (d : ℕ) := Spec (Poly d)

abbrev scalar (d : ℕ) : Space d ⟶ ground :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := Fin d) (R := ℂ)))

def param (x : Model d) : Point (Space d) := Spec.map (CommRingCat.ofHom (MvPolynomial.eval x))

def coord (w : Point (Space d)) : Model d :=
  fun i => (Spec.preimage w).hom (MvPolynomial.X i)

theorem param_scalar (x : Model d) : param x ≫ scalar d = 𝟙 _ := by
  rw [param, scalar, ← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext MvPolynomial.eval_C

theorem coord_param (x : Model d) : coord (param x) = x := by
  funext i
  rw [coord, param, Spec.preimage_map]
  exact MvPolynomial.eval_X i

theorem param_coord {w : Point (Space d)} (h : w ≫ scalar d = 𝟙 _) :
    param (coord w) = w := by
  have h' := congrArg Spec.preimage h
  rw [Spec.preimage_comp, scalar, Spec.preimage_map, Spec.preimage_id] at h'
  suffices hx : CommRingCat.ofHom (MvPolynomial.eval (coord w)) = Spec.preimage w by
    rw [param, hx, Spec.map_preimage]
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    exact (MvPolynomial.eval_C r).trans (ConcreteCategory.congr_hom h' r).symm
  · exact fun i => MvPolynomial.eval_X i

private theorem poly_analytic (x : Model d) (p : MvPolynomial (Fin d) ℂ) :
    AnalyticAt ℂ (fun z => MvPolynomial.eval z p) x := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.eval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul ((ContinuousLinearMap.proj i : Model d →L[ℂ] ℂ).analyticAt _)

theorem param_analytic (x : Model d) : AnalyticPoints param x := by
  apply Filter.Eventually.of_forall
  intro y r
  simp only [complexPointEval, param, Scheme.ΓSpecIso_naturality]
  exact poly_analytic y ((Scheme.ΓSpecIso (Poly d)).hom.hom r)

theorem coord_analytic {a : E → Point (Space d)} {x : E} (ha : AnalyticPoints a x) :
    AnalyticAt ℂ (fun z => coord (a z)) x := by
  have e (w : Point (Space d)) (i : Fin d) :
      coord w i = complexPointEval w ((Scheme.ΓSpecIso (Poly d)).inv.hom (MvPolynomial.X i)) := by
    have h := Scheme.ΓSpecIso_inv_naturality (Spec.preimage w)
    rw [Spec.map_preimage] at h
    have h' : (Scheme.ΓSpecIso (Poly d)).inv ≫
        w.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom = Spec.preimage w := by
      rw [← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (ConcreteCategory.congr_hom h' (MvPolynomial.X i)).symm
  have h := (show RegularNear _ x from ha).self_of_nhds
  have hz (i : Fin d) : AnalyticAt ℂ (fun z => coord (a z) i) x := by
    simp only [e]
    exact h _
  exact AnalyticAt.pi hz

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
