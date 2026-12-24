import Papers.WP.Proof.AlgebraicGeometry.ActualBranchLiftPoints

/-! The two distinct evaluations over each pinched point can be chosen simultaneously. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {K B C : Type} [Field K] [IsAlgClosed K]
    [CommRing B] [CommRing C] [Algebra K B] [Algebra K C] (i : B →ₐ[K] C)

theorem pair_of_lifts (hi : i.toRingHom.IsIntegral) (hj : Function.Injective i)
    (v : B →ₐ[K] K) (h : TwoBranches (RingHom.ker v.toRingHom))
    (hC : ∀ P : Ideal C, ∀ _ : P.IsPrime, P.comap i.toRingHom = RingHom.ker v.toRingHom →
      IsDomain (Localization.AtPrime P)) :
    ∃ w₀ w₁ : C →ₐ[K] K, w₀ ≠ w₁ ∧ (∀ b, w₀ (i b) = v b) ∧ ∀ b, w₁ (i b) = v b := by
  let _ := i.toRingHom.toAlgebra
  have : Algebra.IsIntegral B C := ⟨hi⟩
  obtain ⟨P, Q, hP, hQ, hP', hQ', hd⟩ := TwoBranches.separate (C := C) hj _ h hC
  obtain ⟨w, hw, hw'⟩ := point_of_prime i hi v P hP'
  obtain ⟨t, ht, ht'⟩ := point_of_prime i hi v Q hQ'
  exact ⟨w, t, fun he => hd (by rw [← hw, ← ht, he]), hw', ht'⟩

theorem lift_pairs {σ : Type} (hi : i.toRingHom.IsIntegral) (hj : Function.Injective i)
    (v : σ → B →ₐ[K] K) (hv : Function.Injective v)
    (h : ∀ z, TwoBranches (RingHom.ker (v z).toRingHom))
    (hC : ∀ z, ∀ P : Ideal C, ∀ _ : P.IsPrime,
      P.comap i.toRingHom = RingHom.ker (v z).toRingHom → IsDomain (Localization.AtPrime P)) :
    ∃ w : σ × Bool → C →ₐ[K] K, Function.Injective w ∧
      ∀ p b, w p (i b) = v p.1 b := by
  choose t u hd ht hu using fun z => pair_of_lifts i hi hj (v z) (h z) (hC z)
  let w (x : σ × Bool) := if x.2 then t x.1 else u x.1
  have hh (p : σ × Bool) (b : B) : w p (i b) = v p.1 b := by
    unfold w
    split
    · exact ht _ _
    · exact hu _ _
  refine ⟨w, ?_, hh⟩
  rintro ⟨x, a⟩ ⟨y, b⟩ he
  have he' : x = y := hv (AlgHom.ext fun z => (hh (x, a) z).symm.trans
    ((congrArg (fun f : C →ₐ[K] K => f (i z)) he).trans (hh (y, b) z)))
  subst y
  cases a <;> cases b
  · rfl
  · exact False.elim (hd x he.symm)
  · exact False.elim (hd x he)
  · rfl

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
