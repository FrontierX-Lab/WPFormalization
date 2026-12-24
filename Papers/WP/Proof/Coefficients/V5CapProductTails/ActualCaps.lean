import Papers.WP.Proof.Coefficients.V5CapProductTails.Products
import Papers.WP.Proof.Coefficients.V5FixedGenusTails.BoundaryTails

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.CapProductTails
open Set WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.FixedGenusTails
open scoped BigOperators

/-- Apply finite-product decay to the actual same-G WP cap coefficients.
The only exponent premise compares the explicitly computed scalar exponents;
no coefficient estimate, convergence or supremum field is an input. -/
theorem actual_cap_product_decay (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i)
    (β : ℝ) (hβ : β < -1)
    (hscope : ∀ i, (5*((0 : ℕ) : ℝ)-5)/2+(p i : ℝ)-1 ≤ β)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ∀ i, Fin (p i) → ℝ,
      (∀ i t, L i t ∈ Icc (0 : ℝ) L₀) → ∀ j : ℕ,
      0 ≤ PowerSeries.coeff j (∏ i, boundarySeries P G 0 (p i) (L i)) * xCritical^j ∧
      PowerSeries.coeff j (∏ i, boundarySeries P G 0 (p i) (L i)) * xCritical^j ≤
        C * powerTail β j := by
  let T := {L : ∀ i, Fin (p i) → ℝ // ∀ i t, L i t ∈ Icc (0 : ℝ) L₀}
  let F : T → Fin b → PowerSeries ℝ := fun L i =>
    PowerSeries.rescale xCritical (boundarySeries P G 0 (p i) (L.val i))
  have hF (i : Fin b) (_hi : i ∈ Finset.univ) :
      ∃ C : ℝ, 0 < C ∧ ∀ L : T, ∀ j,
        0 ≤ PowerSeries.coeff j (F L i) ∧
          PowerSeries.coeff j (F L i) ≤ C * powerTail β j := by
    obtain ⟨C,hC,hbound⟩ := bounded_boundary_critical_coefficients P G 0 (p i) (hp i) L₀ hL₀
    refine ⟨C,hC,?_⟩
    intro L j
    have hb := hbound (L.val i) (L.property i) j
    have hpowers : Real.rpow ((j : ℝ)+1) ((5*((0 : ℕ) : ℝ)-5)/2+(p i : ℝ)-1) ≤ powerTail β j :=
      Real.rpow_le_rpow_of_exponent_le (by have hj := Nat.cast_nonneg (α := ℝ) j;linarith) (hscope i)
    have hfinal := hb.2.trans (mul_le_mul_of_nonneg_left hpowers hC.le)
    simpa only [F,PowerSeries.coeff_rescale,boundarySeries,PowerSeries.coeff_mk,mul_comm] using
      And.intro hb.1 hfinal
  obtain ⟨C,hC,hbound⟩ := finite_product_decay Finset.univ β hβ F hF
  refine ⟨C,hC,?_⟩
  intro L hL j
  have hb := hbound (⟨L,hL⟩ : T) j
  have he : (∏ i, F (⟨L,hL⟩ : T) i) =
      PowerSeries.rescale xCritical (∏ i, boundarySeries P G 0 (p i) (L i)) := by
    dsimp only [F]
    rw [map_prod]
  rw [he,PowerSeries.coeff_rescale] at hb
  simpa only [mul_comm] using hb

/-- Any fixed finite product of actual degree-one/two caps has the source
j^(-3/2) upper tail, uniformly on the complete fixed boundary box. -/
theorem mixed_cap_product_tail (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ∀ i, Fin (p i) → ℝ,
      (∀ i t, L i t ∈ Icc (0 : ℝ) L₀) → ∀ j : ℕ,
      0 ≤ PowerSeries.coeff j (∏ i, boundarySeries P G 0 (p i) (L i)) * xCritical^j ∧
      PowerSeries.coeff j (∏ i, boundarySeries P G 0 (p i) (L i)) * xCritical^j ≤
        C * powerTail (-3/2 : ℝ) j := by
  apply actual_cap_product_decay P G b p hp (-3/2) (by norm_num) _ L₀ hL₀
  intro i
  norm_num
  exact hp2 i

/-- If every actual unstable cap has degree one, the stronger j^(-5/2)
tail survives every fixed finite product, with the same box quantifier order. -/
theorem degree_one_cap_product_tail (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : Fin b → Fin 1 → ℝ,
      (∀ i t, L i t ∈ Icc (0 : ℝ) L₀) → ∀ j : ℕ,
      0 ≤ PowerSeries.coeff j (∏ i, boundarySeries P G 0 1 (L i)) * xCritical^j ∧
      PowerSeries.coeff j (∏ i, boundarySeries P G 0 1 (L i)) * xCritical^j ≤
        C * powerTail (-5/2 : ℝ) j := by
  exact actual_cap_product_decay P G b (fun _ => 1) (fun _ => le_rfl)
    (-5/2) (by norm_num) (fun _ => by norm_num) L₀ hL₀

end WP.V5.Stage1.CapProductTails
