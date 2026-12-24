import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralRetainedDisplacementCaps
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ReflectionWaistSupportingCore
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingMarkedFrame
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualSourceCuspCatalogue

/-! The actual compact Green multiplier has common compact original
representatives once the true end plateaus remove its thin points. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped MatrixGroups UpperHalfPlane NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Local.CoreCover WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.SchulzeReflection
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelWaistBorel
open WP.V5.Spectral.FunnelCuffProof WP.Geometry.HyperbolicModel WP.V5.Stage1.MarkedPantsFamilyProposal

private theorem ordinary_cusp_generator_zero (s : ℝ≥0) :
    ((originalOrdinaryCuspPrimitive s 0).val : SL(2,ℝ)) = parabolicA (rho s) := by
  change ((originalWordEquiv s (FreeGroup.of true) : sourceGroup s) : SL(2,ℝ)) = _
  rw [originalWordEquiv_val,wordMatrix]
  simp only [sourceHom,FreeGroup.lift_apply_of,sourceGenerator,rho,ite_true]

private theorem ordinary_cusp_generator_one (s : ℝ≥0) :
    ((originalOrdinaryCuspPrimitive s 1).val : SL(2,ℝ)) = parabolicB (rho s) := by
  change ((originalWordEquiv s (FreeGroup.of false) : sourceGroup s) : SL(2,ℝ)) = _
  rw [originalWordEquiv_val,wordMatrix]
  simp only [sourceHom,FreeGroup.lift_apply_of,sourceGenerator,rho,Bool.false_eq_true,ite_false]

private theorem normalized_fixed_displacements (s : ℝ≥0) (z : ℍ) :
    let P := scaling (s : ℝ)
    let x := P⁻¹ • z
    dist x (((originalOrdinaryCuspPrimitive s 0).val : SL(2,ℝ)) • x) = dist z (parabolicA 2 • z) ∧
    dist x (((originalOrdinaryCuspPrimitive s 1).val : SL(2,ℝ)) • x) =
      dist z (parabolicB (lowerParameter (s : ℝ)) • z) ∧
    dist x (literalPinchingMarkedWord s • x) =
      dist z ((parabolicA 2 * parabolicB (lowerParameter (s : ℝ))) • z) := by
  intro P x
  have hAct (A : SL(2,ℝ)) : dist x (A • x) = dist z ((P*A*P⁻¹) • z) := by
    rw [← (isometry_smul ℍ P).dist_eq,show P • x = z from smul_inv_smul P z]
    congr 1
    simp only [x,mul_smul]
  have hA : P * parabolicA (rho s) * P⁻¹ = parabolicA 2 := scaling_conjugate_A s
  have hB : P * parabolicB (rho s) * P⁻¹ = parabolicB (lowerParameter s) := scaling_conjugate_B s
  rw [ordinary_cusp_generator_zero,ordinary_cusp_generator_one,hAct (parabolicA (rho s)),
    hAct (parabolicB (rho s)),hA,hB,hAct (literalPinchingMarkedWord s)]
  have hMul : P * literalPinchingMarkedWord s * P⁻¹ =
      (P * parabolicA (rho s) * P⁻¹)*(P * parabolicB (rho s) * P⁻¹) := by
    unfold literalPinchingMarkedWord rho
    group
  simp only [hMul,hA,hB,and_self]

/-- The genuine three primitive lower bounds and the actual core
condition imply common compact lifts for the actual nonzero cutoff. -/
theorem exists_literal_green_retained_compact (S : Set ℝ≥0) (hS : IsCompact S) (hS₀ : S.Nonempty)
    (θ : (s : ℝ≥0) → OrbitSurface (sourceGroup s) → ℝ) (e e₀ : ℝ) (he : 0 < e) (he₀ : 0 < e₀)
    (hOrd : ∀ s ∈ S, ∀ x : ℍ, θ s (OrbitSurface.projection (sourceGroup s) x) ≠ 0 →
      ∀ i : Fin 2, 2*e ≤ dist x (((originalOrdinaryCuspPrimitive s i).val : SL(2,ℝ)) • x))
    (hMarked : ∀ s ∈ S, ∀ x : ℍ, θ s (OrbitSurface.projection (sourceGroup s) x) ≠ 0 →
      2*e₀ ≤ dist x (literalPinchingMarkedWord s • x))
    (hCore : ∀ s ∈ S, ∀ (hs : 0 < (s : ℝ)) (x : ℍ),
      θ s (OrbitSurface.projection (sourceGroup s) x) ≠ 0 →
      x ∈ coreDomain (sourceParabolicAtWaist s hs).val.group) :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ s ∈ S,
      {q | θ s q ≠ 0} ⊆ OrbitSurface.projection (sourceGroup s) '' K := by
  apply exists_literal_retained_lifts_of_actual_displacement S hS hS₀
    (fun s => {q | θ s q ≠ 0}) e e₀ he he₀
  intro s hs z hz
  let P := scaling (s : ℝ)
  let x := P⁻¹ • z
  have hDis := normalized_fixed_displacements s z
  dsimp only at hDis
  refine ⟨hDis.1 ▸ hOrd s hs x hz 0,hDis.2.1 ▸ hOrd s hs x hz 1,hDis.2.2 ▸ hMarked s hs x hz,?_⟩
  by_cases h0 : s = 0
  · subst s
    rw [NNReal.coe_zero,radius_zero]
    nlinarith only [sq_nonneg (z.re-1),sq_nonneg z.im]
  have hPos : 0 < (s : ℝ) := lt_of_le_of_ne s.property (Ne.symm (by exact_mod_cast h0))
  let w : Waist := ⟨s,hPos⟩
  have h := literal_core_inside_reflection_waist_exterior w x (hCore s hs hPos x hz)
  change P • x ∈ reflectionWaistExterior (s : ℝ) at h
  rw [show P • x = z from smul_inv_smul P z] at h
  exact h

end WP.V5.Spectral.SchulzeExact
