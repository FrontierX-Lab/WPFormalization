import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealCompactCriterion

/-! Sampling affine points in a quasi-compact open preserves membership. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra

local notation:max "pt " R:max => Spec (CommRingCat.of R)
variable {I : Type} (l : Ultrafilter I) {W : Scheme.{0}} [IsAffine W] (p : W ⟶ pt ℂ)

theorem generic_lift (a : I → Rational p) (U : W.Opens) [CompactSpace U.toScheme]
    (ha : ∀ i, (a i).val (IsLocalRing.closedPoint ℂ) ∈ U) :
    ∃ w : pt (FieldOf l) ⟶ U.toScheme, w ≫ U.ι = generic l p a := by
  classical
  let X := U.toScheme
  let A := X.affineCover.finiteSubcover
  let g (j : A.I₀) := A.f j ≫ U.ι
  have hc (i : I) : ∃ j : A.I₀, ∃ b : Point (A.X j), b ≫ g j = (a i).val := by
    let y : X := ⟨_, ha i⟩
    obtain ⟨j, z, hz⟩ := A.exists_eq y
    have he : (a i).val (IsLocalRing.closedPoint ℂ) ∈ Set.range (g j) :=
      ⟨z, congrArg U.ι hz⟩
    have h : Set.range (a i).val ⊆ Set.range (g j) := by
      rintro _ ⟨t, rfl⟩
      rw [Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
      exact he
    exact ⟨j, IsOpenImmersion.lift _ _ h, IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨j, hj⟩ := frequently_exists.mp ((Eventually.of_forall
    (f := (l : Filter I)) hc).frequently)
  have hb := Ultrafilter.frequently_iff_eventually.mp hj
  obtain ⟨i₀, b₀, _⟩ := hb.exists
  let b (i : I) := if h : ∃ t : Point (A.X j), t ≫ g j = (a i).val then h.choose else b₀
  have he : ∀ᶠ i in (l : Filter I), b i ≫ g j = (a i).val := by
    filter_upwards [hb] with i hi
    simpa only [b, dite_eq_left hi] using hi.choose_spec
  let _ : IsAffine (A.X j) := by dsimp [A]; infer_instance
  refine ⟨write (sample l b) ≫ A.f j, ?_⟩
  rw [Category.assoc]
  apply read_injective
  rw [read_comp, read_write, generic, read_write, ← sample_comp]
  exact RingHom.ext fun r => Germ.coe_eq.mpr
    (he.mono fun i h => congrArg (fun v : Point W => complexPointEval v r) h)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra
