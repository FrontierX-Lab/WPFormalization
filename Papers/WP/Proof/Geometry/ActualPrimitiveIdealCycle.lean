import Papers.WP.Proof.Geometry.ActualIdealOrbitDecomposition
import Mathlib.Algebra.Group.Int.Units

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicDirichlet

/-- The true smallest cycle word generates the ACTUAL primitive cusp stabilizer.
The primitive generator is itself one of the genuine periodic cycle tiles; minimality
forces its first-cycle index to be zero, and the real horizontal action forces n*t=1. -/
theorem actual_ideal_cycle_exponent_unit (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hPole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I)
    (n : ℤ) (hword : actualVertexWord Γ hf o F hD i
      (actualVertexPeriod Γ hf o F hD i) = γ ^ n) : n = 1 ∨ n = -1 := by
  have hWform : inFrame P (actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i)) =
      unipotent ((n : ℝ)*q) ∨
    inFrame P (actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i)) =
      -unipotent ((n : ℝ)*q) := by
    rw [hword, Subgroup.coe_zpow]
    exact signed_inFrame_zpow P γ q hq hform n
  have hfix : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))
      (orderedDirichletVertex Γ o F hD i) = orderedDirichletVertex Γ o F hD i := by
    rw [hPole]
    exact (cusp_boundary_stabilizer_iff Γ γ hγ P q hq hform γ).mpr ⟨1, by simp⟩
  obtain ⟨k, hk, t, ht⟩ := ideal_identifying_tile_decomposition Γ hf o F hD i P hPole
    ((n : ℝ)*q) hWform γ i hfix
  have hret : (actualVertexCycle Γ hf o F hD)^[k] i = i := by
    apply orderedDirichletVertex_injective Γ o F hD
    have hh := periodicCycleTile_inverse_pole Γ hf o F hD i k t
    rw [← ht] at hh
    have hi : orderedDirichletVertex Γ o F hD i ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall, dist_zero_right]
      exact dirichletVertices_norm_le_one Γ hf o F hD _
        (dirichletVertexEnumeration Γ o F hD i).2
    have hg := congrArg (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))⁻¹) hfix
    rw [kleinAction_inv_closedDisk _ hi] at hg
    exact hh.symm.trans hg.symm
  have hk0 : k = 0 := by
    by_contra hne
    exact (not_le_of_gt hk) (actualVertexCycle_no_early_return Γ hf o F hD i k
      (Nat.pos_of_ne_zero hne) hret)
  subst k
  have he : γ = γ^(n*t) := by
    rw [periodicCycleTile] at ht
    change γ = (actualVertexWord Γ hf o F hD i
      (actualVertexPeriod Γ hf o F hD i))^t * (1:Γ)⁻¹ at ht
    simpa only [inv_one, mul_one, hword, zpow_mul] using ht
  have hact := congrArg (fun a : Γ => (a : SL(2, ℝ)) • (P • UpperHalfPlane.I)) he
  have hone := framed_parabolic_zpow P γ q hform (1:ℤ) UpperHalfPlane.I
  simp only [zpow_one, Int.cast_one, one_mul] at hone
  rw [hone] at hact
  have hpow := framed_parabolic_zpow P γ q hform (n*t) UpperHalfPlane.I
  rw [show ((γ^(n*t) : Γ) : SL(2, ℝ)) = (γ : SL(2, ℝ))^(n*t) by simp] at hact
  rw [hpow] at hact
  have hcancel := congrArg (fun z : ℍ => P⁻¹ • z) hact
  simp only [inv_smul_smul] at hcancel
  have hx := congrArg UpperHalfPlane.re hcancel
  change q+UpperHalfPlane.I.re = ((n*t : ℤ):ℝ)*q+UpperHalfPlane.I.re at hx
  have hntr : ((n*t : ℤ):ℝ) = 1 := by apply (mul_right_cancel₀ hq); linarith
  have hnt : n*t = 1 := by exact_mod_cast hntr
  exact Int.isUnit_eq_one_or (isUnit_iff_exists_inv.mpr ⟨t, hnt⟩)

/-- Full actual ideal-vertex conclusion on the original core-centered Dirichlet polygon:
its Γ-identifications are exactly its actual ν-cycles, and its true smallest cycle word
is a primitive parabolic generator or its inverse. The cusp/frame/power are constructed,
not added as fields or assumptions. -/
theorem exists_actual_primitive_ideal_cycle (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (hi : ‖orderedDirichletVertex Γ o F hD i‖ = 1) :
    ∃ γ ∈ finiteMeetingPrimitiveLifts Γ hf o ho, ∃ (P : SL(2, ℝ)) (q : ℝ) (n : ℤ),
      q ≠ 0 ∧ (n = 1 ∨ n = -1) ∧
      (inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) ∧
      orderedDirichletVertex Γ o F hD i =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I ∧
      actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i) = γ^n ∧
      0 < (n : ℝ)*q ∧
      |Matrix.trace (actualVertexWord Γ hf o F hD i
        (actualVertexPeriod Γ hf o F hD i) : SL(2, ℝ)).val| = 2 ∧
      ∀ j : Fin (dirichletVertices Γ o F).card,
        (∃ a : Γ, kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ)))
          (orderedDirichletVertex Γ o F hD i) = orderedDirichletVertex Γ o F hD j) ↔
        ∃ k : ℕ, k < actualVertexPeriod Γ hf o F hD i ∧
          (actualVertexCycle Γ hf o F hD)^[k] i = j := by
  obtain ⟨γ, hγF, P, q, n, hq, _, _, hform, hpole, hword, hWform, _, htrace⟩ :=
    exists_actual_ideal_cycle_parabolic_holonomy Γ hf o ho F hD i hi
  have hγ := ((mem_finiteMeetingPrimitiveLifts Γ hf o ho γ).mp hγF).1
  refine ⟨γ, hγF, P, q, n, hq,
    actual_ideal_cycle_exponent_unit Γ hf o F hD i γ hγ P q hq hform hpole n hword,
    hform, hpole, hword, cycle_shift_positive Γ hf o F hD i P hpole _ hWform,
    htrace, ?_⟩
  exact fun j => actual_ideal_orbit_iff_cycle Γ hf o F hD i P hpole _ hWform j

end WP.Geometry.HyperbolicDirichlet
