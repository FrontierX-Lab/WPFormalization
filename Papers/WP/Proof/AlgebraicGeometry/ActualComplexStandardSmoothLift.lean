import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSmoothFramedChart

/-! An analytic lifting lemma for smooth maps on affine neighbourhoods. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

open Filter
open scoped _root_.Topology ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {S T : Scheme.{0}} {x : E}

namespace SmoothLift

theorem polynomial {R : Type} [CommRing R] {d : ℕ}
    {a : E → R →+* ℂ} (ha : RegularNear a x) (u : Fin d → ℂ) :
    RegularNear (fun z => MvPolynomial.eval₂Hom (a z) u) x := by
  filter_upwards [ha] with y hy
  intro p
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.eval₂Hom_C]
    exact hy r
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have h (z : E) : MvPolynomial.eval₂Hom (a z) u (MvPolynomial.X i) = u i :=
      MvPolynomial.eval₂_X _ _ _
    simp only [map_mul, h]
    exact hp.mul analyticAt_const

theorem standard [CompleteSpace E] {R A : Type} [CommRing R] [CommRing A]
    {f : R →+* A} (hf : f.IsStandardSmooth)
    {a : E → R →+* ℂ} (ha : RegularNear a x) {w : A →+* ℂ} (hw : w.comp f = a x) :
    ∃ b : E → A →+* ℂ, b x = w ∧ (∀ᶠ z in 𝓝 x, (b z).comp f = a z) ∧ RegularNear b x := by
  obtain ⟨d,g,hg,he⟩ := hf.exists_etale_mvPolynomial
  let P := MvPolynomial (Fin d) R
  let _ : Algebra P A := g.toAlgebra
  let _ : Algebra.Etale P A := RingHom.etale_algebraMap.mp he
  let u := fun i : Fin d => w (g (MvPolynomial.X i))
  have hw' : w.comp (algebraMap P A) = MvPolynomial.eval₂Hom (a x) u := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [MvPolynomial.eval₂Hom_C, ← hw, ← hg]
      rfl
    · intro i
      exact (MvPolynomial.eval₂_X (a x) u i).symm
  obtain ⟨b,hb⟩ := etale_lift (polynomial ha u) hw'
  refine ⟨b, hb.at_center, ?_, hb.analytic⟩
  filter_upwards [hb.over] with z hz
  rw [← hg, ← RingHom.comp_assoc, show (b z).comp g = _ from hz]
  exact RingHom.ext fun r => MvPolynomial.eval₂Hom_C _ _ _

end SmoothLift

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
