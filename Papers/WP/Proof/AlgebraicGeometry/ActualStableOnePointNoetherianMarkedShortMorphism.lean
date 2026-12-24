import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointOriginalProjectiveMapFromShortPoles
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointNoetherianOriginalShortPoleAlgebra
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointRelativePoleFiniteLine
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRelativeOriginalMarkedPoleChart

/-! The original marked Weierstrass morphism over a local Noetherian base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 Polynomial
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

variable {R : Type} [CommRing R] [Algebra ℚ R] [IsLocalRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
private theorem residue_charZero : CharZero (IsLocalRing.ResidueField R) :=
  charZero_of_injective_ringHom
    ((algebraMap R (IsLocalRing.ResidueField R)).comp (algebraMap ℚ R)).injective

set_option maxHeartbeats 2250000 in
-- The two affine opens come from the original Cartier chart and the actual double pole pencil.
/-- The marked morphism to the actual short cubic is obtained from the original relative poles.
Its restriction to the original affine puncture is an isomorphism onto the affine short chart. -/
theorem exists_actualStableOnePointNoetherian_markedShortMorphism
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1) :
    ∃ (A B : R) (f : F.prestable.curve ⟶ projectiveCurve R A B) (V : F.prestable.curve.Opens),
      f ≫ toBase R A B = F.prestable.projection ∧ F.prestable.marks 0 ≫ f = mark R A B ∧
      (V : Set F.prestable.curve) = (Set.range (F.prestable.marks 0))ᶜ ∧
      ∃ E : V.toScheme ≅ (chartOpen R A B 2).toScheme,
        V.ι ≫ f = E.hom ≫ (chartOpen R A B 2).ι := by
  let : CharZero (IsLocalRing.ResidueField R) := residue_charZero
  let σ := F.prestable.marks (0 : Fin 1)
  obtain ⟨U, V, t, ε, hV, hCover, hBasic, hRegular, _, hPre, hEval, hKer⟩ :=
    exists_actualStableRelativeOriginalMarkedPoleChart F (0 : Fin 1)
  obtain ⟨_, V₁, _, hV₁, _, _, _, hAffineV₁, _⟩ :=
    exists_actualStableOnePoint_noetherianFiniteLineWithAffineMarkedComplement F
  have hAffineV : IsAffineOpen V := (SetLike.coe_injective (hV₁.trans hV.symm)) ▸ hAffineV₁
  have hEval' : ε = actualMarkedOpenEvaluation σ U.val hPre.ge := hEval
  have hKer' : RingHom.ker (actualMarkedOpenEvaluation σ U.val hPre.ge) = Ideal.span {t} :=
    hEval' ▸ hKer
  have hRange : Set.range σ ⊆ Set.range U.val.ι := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨σ z, hPre.ge (Opens.mem_top z)⟩, rfl⟩
  let j := IsOpenImmersion.lift U.val.ι σ hRange
  have hj : j ≫ U.val.ι = σ := IsOpenImmersion.lift_fac _ _ _
  have ht : evaluateOriginalOpenMark R U.val j t = 0 := by
    have h : t ∈ RingHom.ker (actualMarkedOpenEvaluation σ U.val hPre.ge) := by
      rw [hKer']
      exact Ideal.mem_span_singleton_self t
    change actualMarkedOpenEvaluation σ U.val hPre.ge t = 0 at h
    rw [actualMarkedOpenEvaluation_factorization σ U.val hPre.ge j hj] at h
    exact h
  obtain ⟨A, B, x, y, a, b, hx, hy, hEq, e, hRead⟩ :=
    exists_actualStableOnePointNoetherianOriginalShortPoleAlgebra F U.val V U.property
      hCover hV hPre.ge t hRegular hBasic hKer'
  obtain ⟨f, hBase, hMark, E, hRestrict⟩ :=
    exists_actualOnePointOriginalShortProjectiveMap_of_originalPoles F U.val V U.property
      hAffineV hV j hj t ht hRegular hBasic A B x y a b hx hy hEq ⟨e, hRead⟩
  exact ⟨A, B, f, V, hBase, hMark, hV, E, hRestrict⟩

end WP.AlgebraicGeometry.MarkedCurves
