import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFourShuffleValue

/-! The actual real (4,2) shuffle wedge in all fifteen ordered slots. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Equiv WP.Geometry.Cohomology
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.FibreIntegral.Six

abbrev I := Fin 4 ⊕ Fin 2
abbrev Q := Perm.ModSumCongr (Fin 4) (Fin 2)
abbrev a : I := Sum.inl 0
abbrev b : I := Sum.inl 1
abbrev c : I := Sum.inl 2
abbrev d : I := Sum.inl 3
abbrev e : I := Sum.inr 0
abbrev f : I := Sum.inr 1

def rep : Fin 15 → Perm I :=
  ![1,
    swap d e,
    swap c d * swap d e,
    swap b c * swap c d * swap d e,
    swap a b * swap b c * swap c d * swap d e,
    swap d f * swap e f,
    swap c d * swap d f * swap e f,
    swap b c * swap c d * swap d f * swap e f,
    swap a b * swap b c * swap c d * swap d f * swap e f,
    swap c e * swap d f,
    swap b c * swap c e * swap d f,
    swap a b * swap b c * swap c e * swap d f,
    swap b d * swap c e * swap d f * swap e f,
    swap a b * swap b d * swap c e * swap d f * swap e f,
    swap a c * swap b d * swap c e * swap d f]

def index (i : Fin 15) : Q := Quotient.mk'' (rep i)

theorem card : Nat.card Q = 15 := by
  let g := Perm.sumCongrHom (Fin 4) (Fin 2)
  have h := g.range.card_eq_card_quotient_mul_card_subgroup
  have e := MonoidHom.ofInjective (show Function.Injective g from Perm.sumCongrHom_injective)
  rw [← Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card (α := Perm I),
    Nat.card_eq_fintype_card (α := Perm (Fin 4)), Nat.card_eq_fintype_card (α := Perm (Fin 2)),
    Fintype.card_perm, Fintype.card_perm, Fintype.card_perm, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at h
  change 720 = Nat.card Q * 48 at h
  omega

set_option maxHeartbeats 2400000 in
-- Check the image of each of the fifteen right pairs in the displayed permutations.
private theorem distinct :
    ∀ i j : Fin 15, (∀ t : Fin 2, ((rep i)⁻¹ (rep j (Sum.inr t))).isRight = true) → i = j := by
  decide

theorem injective : Function.Injective index := by
  intro i j h
  obtain ⟨⟨l, r⟩, he⟩ := QuotientGroup.eq.mp
    (show (rep i : Q) = (rep j : Q) from h)
  apply distinct
  intro t
  change (((rep i)⁻¹ * rep j) (Sum.inr t)).isRight = true
  rw [← he]
  rfl

def enumerate : Fin 15 ≃ Q :=
  Equiv.ofBijective index (by
    classical
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact ⟨injective, card.symm⟩)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : E [⋀^Fin 4]→L[ℝ] ℝ) (β : E [⋀^Fin 2]→L[ℝ] ℝ)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem pair (f : Fin 2 → E) : f = ![f 0, f 1] := by
  funext i
  fin_cases i <;> rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem quad (g : Fin 4 → E) : g = ![g 0, g 1, g 2, g 3] := by
  funext i
  fin_cases i <;> rfl

def term (v : Fin 6 → E) (s : Q) : ℝ :=
  (LinearMap.mul' ℝ ℝ) ((AlternatingMap.domCoprod.summand
    α.toAlternatingMap β.toAlternatingMap s) (v ∘ finSumFinEquiv))

theorem expand (v : Fin 6 → E) :
    actualRealContinuousWedge 4 2 α β v = ∑ i : Fin 15, term α β v (index i) := by
  change actualRealExteriorShuffleProduct 4 2 α.toAlternatingMap β.toAlternatingMap v = _
  rw [actualRealExteriorShuffleProduct_apply, AlternatingMap.domDomCongr_apply,
    LinearMap.compAlternatingMap_apply, AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum]
  exact (Equiv.sum_comp enumerate (term α β v)).symm

def coordinate (v : Fin 6 → E) (s : Perm I) (i : I) : E := v (finSumFinEquiv (s i))

theorem term_value (v : Fin 6 → E) (i : Fin 15) :
    term α β v (index i) =
      Perm.sign (rep i) • (α ![coordinate v (rep i) a, coordinate v (rep i) b,
        coordinate v (rep i) c, coordinate v (rep i) d] *
        β ![coordinate v (rep i) e, coordinate v (rep i) f]) := by
  simp only [term, index, AlternatingMap.domCoprod.summand_mk'', _root_.smul_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply]
  let L (j : Fin 4) := coordinate v (rep i) (.inl j)
  let R (j : Fin 2) := coordinate v (rep i) (.inr j)
  change (LinearMap.mul' ℝ ℝ) (Perm.sign (rep i) • (α L ⊗ₜ[ℝ] β R)) = _
  rw [Units.smul_def, map_zsmul, LinearMap.mul'_apply, quad L, pair R]
  rfl

theorem signs : ∀ i, Perm.sign (rep i) =
    ![1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1] i := by
  intro i
  fin_cases i <;> simp [rep, a, b, c, d, e, f]

set_option maxHeartbeats 3600000 in
-- The six slots are in their intrinsic order in each of the two factors.
theorem wedge (u v w x y t : E) :
    actualRealContinuousWedge 4 2 α β ![u,v,w,x,y,t] =
      α ![u,v,w,x] * β ![y,t]
      - α ![u,v,w,y] * β ![x,t]
      + α ![u,v,x,y] * β ![w,t]
      - α ![u,w,x,y] * β ![v,t]
      + α ![v,w,x,y] * β ![u,t]
      + α ![u,v,w,t] * β ![x,y]
      - α ![u,v,x,t] * β ![w,y]
      + α ![u,w,x,t] * β ![v,y]
      - α ![v,w,x,t] * β ![u,y]
      + α ![u,v,y,t] * β ![w,x]
      - α ![u,w,y,t] * β ![v,x]
      + α ![v,w,y,t] * β ![u,x]
      + α ![u,x,y,t] * β ![v,w]
      - α ![v,x,y,t] * β ![u,w]
      + α ![w,x,y,t] * β ![u,v] := by
  rw [expand]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    term_value, signs]
  change (1 : ℤˣ) • (α ![u,v,w,x] * β ![y,t]) +
    ((-1 : ℤˣ) • (α ![u,v,w,y] * β ![x,t]) +
    ((1 : ℤˣ) • (α ![u,v,x,y] * β ![w,t]) +
    ((-1 : ℤˣ) • (α ![u,w,x,y] * β ![v,t]) +
    ((1 : ℤˣ) • (α ![v,w,x,y] * β ![u,t]) +
    ((1 : ℤˣ) • (α ![u,v,w,t] * β ![x,y]) +
    ((-1 : ℤˣ) • (α ![u,v,x,t] * β ![w,y]) +
    ((1 : ℤˣ) • (α ![u,w,x,t] * β ![v,y]) +
    ((-1 : ℤˣ) • (α ![v,w,x,t] * β ![u,y]) +
    ((1 : ℤˣ) • (α ![u,v,y,t] * β ![w,x]) +
    ((-1 : ℤˣ) • (α ![u,w,y,t] * β ![v,x]) +
    ((1 : ℤˣ) • (α ![v,w,y,t] * β ![u,x]) +
    ((1 : ℤˣ) • (α ![u,x,y,t] * β ![v,w]) +
    ((-1 : ℤˣ) • (α ![v,x,y,t] * β ![u,w]) +
    ((1 : ℤˣ) • (α ![w,x,y,t] * β ![u,v]))))))))))))))) = _
  simp [Units.smul_def]
  ring

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.FibreIntegral.Six
