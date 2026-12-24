import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Selecting original pole columns from geometric linear combinations. -/

noncomputable section
set_option autoImplicit false

open Module TensorProduct

namespace WP.AlgebraicGeometry

variable {K : Type} [Field K] {g n : ℕ} {N : Type} [AddCommGroup N] [Module K N]

/-- If a span contains g independent directions, retain g distinct original indices. -/
theorem exists_actualIndependentPoleColumns (c : Fin n → N) (v : Fin g → N)
    (hv : LinearIndependent K v) (h : ∀ i, v i ∈ Submodule.span K (Set.range c)) :
    ∃ j : Fin g ↪ Fin n, LinearIndependent K (c ∘ j) := by
  classical
  obtain ⟨ι, r, hr, hspan, hli⟩ := exists_linearIndependent' K c
  let : Finite ι := Finite.of_injective r hr
  let : Fintype ι := Fintype.ofFinite ι
  have hs : ∀ i, v i ∈ Submodule.span K (Set.range (c ∘ r)) := by rwa [hspan]
  have hk := (Basis.span hli).card_le_card_of_linearIndependent (hv.codRestrict _ hs)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hk
  exact ⟨j.trans ⟨r, hr⟩, hli.comp j j.injective⟩

variable {R P M : Type} [CommRing R] [Algebra R K] [AddCommGroup P] [Module R P]
  [AddCommGroup M] [Module R M]

/-- The matrix over the original ring sends a coordinate basis vector to the
chosen column, with no coefficients from the field extension. -/
def actualPoleColumnMap (z : Fin n → P) (j : Fin g ↪ Fin n) : (Fin g → R) →ₗ[R] P :=
  (Pi.basisFun R (Fin g)).constr R (z ∘ j)

/-- Select columns over R by checking independent combinations only over K.
The congruence is in the target modulo the actual boundary submodule. -/
theorem exists_actualPoleColumnMap_independent {V : Type} [AddCommGroup V] [Module K V]
    (B : Submodule K N) (p : P →ₗ[R] M) (u : K ⊗[R] M →ₗ[K] N) (z : Fin n → P)
    (a : Basis (Fin g) K V) (t : V →ₗ[K] N) (ht : ∀ v, t v ∈ B → v = 0)
    (hs : ∀ i, ∃ α : Fin n → K,
      t (a i) - ∑ j, α j • u ((1 : K) ⊗ₜ[R] p (z j)) ∈ B) :
    ∃ j : Fin g ↪ Fin n, ∀ v,
      u (((p.comp (actualPoleColumnMap (R := R) z j)).baseChange K) v) ∈ B → v = 0 := by
  classical
  let c (j : Fin n) := B.mkQ (u ((1 : K) ⊗ₜ[R] p (z j)))
  let l := B.mkQ.comp t
  have hl : Function.Injective l := by
    apply (injective_iff_map_eq_zero _).mpr
    exact fun v hv => ht v ((Submodule.Quotient.mk_eq_zero _).mp hv)
  have him : ∀ i, l (a i) ∈ Submodule.span K (Set.range c) := by
    intro i
    obtain ⟨α, hα⟩ := hs i
    have he : l (a i) = ∑ j, α j • c j := by
      have hz : B.mkQ (t (a i) - ∑ j, α j • u ((1 : K) ⊗ₜ[R] p (z j))) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hα
      rw [map_sub, map_sum, sub_eq_zero] at hz
      simp only [map_smul] at hz
      exact hz
    rw [he]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  obtain ⟨j, hj⟩ := exists_actualIndependentPoleColumns c (l ∘ a)
    (a.linearIndependent.map' l (LinearMap.ker_eq_bot.mpr hl)) him
  let b := (Pi.basisFun R (Fin g)).baseChange K
  let d := p.comp (actualPoleColumnMap (R := R) z j)
  let q := B.mkQ.comp (u.comp (d.baseChange K))
  have hq : Function.Injective q := by
    apply LinearMap.injective_of_linearIndependent b.span_eq
    have he : q ∘ b = c ∘ j := by
      funext i
      change B.mkQ (u (d.baseChange K ((Pi.basisFun R (Fin g)).baseChange K i))) = _
      rw [Basis.baseChange_apply, LinearMap.baseChange_tmul]
      change B.mkQ (u ((1 : K) ⊗ₜ[R]
        p ((Pi.basisFun R (Fin g)).constr R (z ∘ j) (Pi.basisFun R (Fin g) i)))) = _
      rw [Basis.constr_basis]
      rfl
    rwa [he]
  refine ⟨j, fun v hv => hq ?_⟩
  exact ((Submodule.Quotient.mk_eq_zero _).mpr hv).trans (map_zero q).symm

end WP.AlgebraicGeometry
