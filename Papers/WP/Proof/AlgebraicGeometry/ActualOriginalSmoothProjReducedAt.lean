import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalSmoothProjUnchangedAt

/-! Actual geometrically reduced source charts of the original expansion above the smooth closed marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X]
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [GeometricallyReduced f] (σ : Y ⟶ X) [IsClosedImmersion σ]
  (hσ : σ ≫ f = 𝟙 Y) (U : X.affineOpens) (hU : U.val ≤ f ⁻¹ᵁ (σ ⁻¹ᵁ U.val))

private abbrev W := σ ⁻¹ᵁ U.val
private abbrev A := Γ(X, U.val)
private abbrev R := Γ(Y, W σ U)
private abbrev hW := U.property.preimage σ
private abbrev fU := Spec.map (f.appLE (W σ U) U.val hU)
private abbrev σU := Spec.map (σ.app U.val)
private abbrev c := actualIdealDualRelativeProj_toBase σ.ker

include hσ in
/-- Above the smooth point of its own actual closed fibre, the original
marking expansion has a geometrically reduced affine source chart. -/
theorem actualOriginalSmoothProj_reducedChartAtClosedFibre
    (m : Ideal (R σ U)) [m.IsMaximal] :
    let K := R σ U ⧸ m
    letI : Field K := Ideal.Quotient.field m
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
    let s : Spec (R σ U) := ⟨m, inferInstance⟩
    ∀ (x : ↥(pullback i (fU f σ U hU))), SmoothAt (pullback.fst i (fU f σ U hU)) x →
      pullback.snd i (fU f σ U hU) x = σU σ U s →
      ∀ (z : actualIdealDualRelativeProj σ.ker), c σ z = σ ((hW σ U).fromSpec s) →
        ∃ (Q : Scheme.{0}) (j : Q ⟶ actualIdealDualRelativeProj σ.ker) (q : Q),
          j q = z ∧ Flat j ∧ GeometricallyReduced (j ≫ c σ ≫ f) := by
  intro K i s x hxSmooth hx z hz
  let : Field K := Ideal.Quotient.field m
  obtain ⟨V, hV, hIso⟩ := actualOriginalSmoothProj_unchangedAffineAtClosedFibre f σ hσ U hU m x hxSmooth hx z hz
  exact actualIdealDualRelativeProj_unchangedReducedChartAt σ.ker f V z hV hIso

end WP.AlgebraicGeometry.MarkedCurves
