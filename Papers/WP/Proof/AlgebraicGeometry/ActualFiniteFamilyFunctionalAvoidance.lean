import Mathlib.Algebra.Algebra.Hom
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Field.Basic

/-! One vector distinguishes a finite collection of distinct linear evaluations. -/

namespace WP.NefFoundations

theorem exists_avoiding_finite_linear_zeros {K V ι : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] (evaluation : ι → V →ₗ[K] K) (S : Finset ι)
    (hNonzero : ∀ i, ∃ y, evaluation i y ≠ 0) :
    ∃ x, ∀ i ∈ S, evaluation i x ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := hNonzero a
    let forbidden (i : ι) := -(evaluation i x) / evaluation i y
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((insert a S).image forbidden)
    refine ⟨x + t • y, fun i hi hZero => ?_⟩
    have heq : evaluation i x + t * evaluation i y = 0 := by
      simpa only [map_add, map_smul, smul_eq_mul] using hZero
    by_cases hY : evaluation i y = 0
    · have hI : i ∈ S := (Finset.mem_insert.mp hi).resolve_left fun h => hy (h ▸ hY)
      exact hx i hI (by simpa only [hY, mul_zero, add_zero] using heq)
    · have ht' : t = forbidden i := (eq_div_iff hY).mpr (by
        calc
          t * evaluation i y = (t * evaluation i y + evaluation i x) - evaluation i x :=
            (add_sub_cancel_right _ _).symm
          _ = -(evaluation i x) := by rw [add_comm, heq, zero_sub])
      exact ht (ht'.symm ▸ Finset.mem_image_of_mem forbidden hi)

/-- An actual field-valued point separates all distinct translates on a single ring element. -/
theorem exists_distinguishing_algHom_family {K B ι : Type*} [Field K] [Infinite K]
    [CommRing B] [Algebra K B] [Finite ι] (f : ι → B →ₐ[K] K)
    (hDistinct : Function.Injective f) : ∃ b : B, Function.Injective (fun i => f i b) := by
  classical
  let _ := Fintype.ofFinite ι
  let J := {pair : ι × ι // pair.1 ≠ pair.2}
  let read (a : J) : B →ₗ[K] K := (f a.1.1).toLinearMap - (f a.1.2).toLinearMap
  have hNonzero (a : J) : ∃ y, read a y ≠ 0 := by
    have h : ¬ ∀ y, f a.1.1 y = f a.1.2 y := by
      intro hall
      exact a.2 (hDistinct (AlgHom.ext hall))
    obtain ⟨y, hy⟩ := not_forall.mp h
    exact ⟨y, sub_ne_zero.mpr hy⟩
  obtain ⟨b, hb⟩ := exists_avoiding_finite_linear_zeros read Finset.univ hNonzero
  refine ⟨b, fun i j h => ?_⟩
  by_contra hn
  exact hb ⟨(i, j), hn⟩ (Finset.mem_univ _) (sub_eq_zero.mpr h)

/-- A trivial stabilizer of the original point supplies one regular function whose translates
take pairwise different values at that point. -/
theorem exists_distinguishing_free_orbit {K B G : Type*} [Field K] [Infinite K]
    [CommRing B] [Algebra K B] [Group G] [Finite G] [MulSemiringAction G B]
    [SMulCommClass G K B] (ev : B →ₐ[K] K)
    (hFree : ∀ g : G, g ≠ 1 → ∃ b : B, ev (g • b) ≠ ev b) :
    ∃ b : B, Function.Injective (fun g : G => ev (g • b)) := by
  let f (g : G) : B →ₐ[K] K := ev.comp (MulSemiringAction.toAlgHom K B g)
  have hInj : Function.Injective f := by
    intro g h he
    by_contra hne
    obtain ⟨b, hb⟩ := hFree (g * h⁻¹) (by simpa only [Ne, mul_inv_eq_one] using hne)
    have heq : ev (g • h⁻¹ • b) = ev (h • h⁻¹ • b) :=
      DFunLike.congr_fun he (h⁻¹ • b)
    rw [← mul_smul, smul_inv_smul] at heq
    exact hb heq
  exact exists_distinguishing_algHom_family f hInj

end WP.NefFoundations
