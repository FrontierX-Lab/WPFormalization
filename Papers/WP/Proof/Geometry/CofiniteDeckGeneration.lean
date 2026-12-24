import Papers.WP.Proof.Geometry.ActualFiniteDirichlet
import Mathlib.GroupTheory.Finiteness

/-! The finite comparisons defining a cofinite Dirichlet cell generate
the same deck group. This uses the true subgroup orbit minimum. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicDirichlet

/-- Any finite family defining the full Dirichlet cell generates its original
free discrete deck group. -/
theorem closure_eq_top_of_finite_dirichlet_comparisons
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : ℍ) (F : Finset Γ)
    (hF : ∀ z : ℍ, z ∈ dirichletCell Γ o ↔ ∀ a ∈ F, dist z o ≤ dist z (a • o)) :
    Subgroup.closure (F : Set Γ) = ⊤ := by
  let H := Subgroup.closure (F : Set Γ)
  let K := H.map Γ.subtype
  have hK : K ≤ Γ := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := Subgroup.mem_map.mp ha
    exact b.property
  let : DiscreteTopology K :=
    DiscreteTopology.of_subset (s := (Γ : Set SL(2, ℝ))) inferInstance hK
  apply top_unique
  intro g _
  let a := nearestDeck K o (g • o)
  let y : ℍ := a⁻¹ • (g • o)
  have hyK : y ∈ dirichletCell K o := nearest_inverse_mem_dirichletCell K o (g • o)
  have hyΓ : y ∈ dirichletCell Γ o := by
    apply (hF y).mpr
    intro b hb
    have hbH : b ∈ H := Subgroup.subset_closure hb
    let bK : K := ⟨b, Subgroup.mem_map.mpr ⟨b, hbH, rfl⟩⟩
    exact hyK bK
  obtain ⟨aΓ, haH, ha⟩ := Subgroup.mem_map.mp a.property
  have hy : (aΓ⁻¹ * g) • o = y := by
    rw [mul_smul]
    change (aΓ.val⁻¹ : SL(2, ℝ)) • (g • o) = (a.val⁻¹ : SL(2, ℝ)) • (g • o)
    rw [show aΓ.val = a.val from ha]
  have hDist := hyΓ (aΓ⁻¹ * g)
  rw [hy, dist_self] at hDist
  have hyo : y = o := dist_eq_zero.mp (le_antisymm hDist dist_nonneg)
  have haEq : aΓ⁻¹ * g = 1 :=
    IsCancelSMul.right_cancel _ _ o (hy.trans (hyo.trans (one_smul Γ o).symm))
  have hg : g = aΓ := by
    calc
      g = aΓ * (aΓ⁻¹ * g) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
      _ = aΓ := by rw [haEq, mul_one]
  exact hg ▸ haH

/-- Finite area produces a finite set of generators for the same free
coherent deck group on the upper half-plane. -/
theorem cofinite_deck_finitelyGenerated
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) : Group.FG Γ := by
  obtain ⟨o, _, F, hF⟩ := exists_actual_center_finite_dirichlet Γ hf
  exact Group.fg_def.mpr ⟨F, closure_eq_top_of_finite_dirichlet_comparisons Γ o F hF⟩

end WP.Geometry.HyperbolicDirichlet
