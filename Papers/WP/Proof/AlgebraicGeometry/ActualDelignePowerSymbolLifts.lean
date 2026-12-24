import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePowerSymbol
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneBasisLifting

/-! Constructing the four section bases from the exact sequences of the two divisors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {g n d r s m k l : ℕ}
    {F G H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

namespace Cut

variable (C : Cut F l k)

/-- Restriction to the ordered rational points, using their local frames. -/
def restrict : ringOf F →ₗ[R] (Fin k → R) :=
  LinearMap.pi (fun i => (C.eval i).toLinearMap)

/-- Exactness of the restriction of one power to the split divisor. -/
structure Exact (d : ℕ) : Prop where
  recover : ∀ z ∈ actualStablePowerPiece F (l + d), C.restrict z = 0 →
    ∃ w ∈ actualStablePowerPiece F d, C.eqn * w = z
  onto : ∀ v, ∃ z ∈ actualStablePowerPiece F (l + d), C.restrict z = v

variable {C}

theorem columns (h : IsLeftRegular C.eqn) (he : C.Exact d) (x : SectionBasis F d r) :
    Nonempty (Columns C x (l + d)) := by
  let f : ringOf F →ₗ[R] ringOf F := LinearMap.mul R _ C.eqn
  let U := (actualStablePowerPiece F d).map f
  let V := actualStablePowerPiece F (l + d)
  let i := AlgHom.id R (ringOf F)
  have hm : ∀ z ∈ U, i z ∈ V := by
    rintro _ ⟨w, hw, rfl⟩
    exact SetLike.mul_mem_graded (A := actualStablePowerPiece F) C.grade hw
  have hk : Kills U i C.restrict := by
    rintro _ ⟨w, _, rfl⟩
    ext j
    change C.eval j (C.eqn * w) = 0
    rw [map_mul, C.vanishes, zero_mul]
  have hr : Recovers U V i C.restrict := by
    intro z hz heq
    exact ⟨z, he.recover z hz heq, rfl⟩
  have hh : Function.Injective f := h
  have hl := x.independent.map' f (LinearMap.ker_eq_bot.mpr hh)
  have hs : Submodule.span R (Set.range (f ∘ x.val)) = U := by
    rw [Set.range_comp, ← Submodule.map_span, x.span]
  let b := Pi.basisFun R (Fin k)
  obtain ⟨y, hli, hsp, ho, hn⟩ := Jets.lift_family U V i C.restrict (f ∘ x.val) b
    Function.injective_id hm hk hr he.onto hl hs b.linearIndependent b.span_eq
  refine ⟨⟨⟨y, hli, hsp⟩, ho, ?_⟩⟩
  intro j t
  have ht := congrFun (hn t) j
  change C.eval j (y (Fin.natAdd r t)) = b t j at ht
  simpa [b, Pi.basisFun_apply, Pi.single_apply] using ht

end Cut

/-- Only the two multiplication exact sequences in the adjacent degrees
enter the comparison of the logarithmic determinant. -/
theorem data (x : Triple F) (C : Cut F 3 k) (D : Cut F 2 l)
    (hc : IsLeftRegular C.eqn) (hd : IsLeftRegular D.eqn)
    (h₂ : C.Exact 2) (h₃ : C.Exact 3) (j₃ : D.Exact 3) (j₄ : D.Exact 4) :
    Nonempty (Data x k l) := by
  obtain ⟨c5⟩ := Cut.columns hc h₂ x.two
  obtain ⟨c6⟩ := Cut.columns hc h₃ x.three
  obtain ⟨q5⟩ := Cut.columns hd j₃ x.three
  obtain ⟨q6⟩ := Cut.columns hd j₄ x.four
  exact ⟨⟨C, D, c5, c6, q5, q6⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
