import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDisk

/-! The deck transformation for a whole logarithmic period is a power. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local.ConformalWitness.FiniteCuspCap
local notation "SL₂" => SL(2, ℝ)
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)

theorem waist_log_monodromy {F : ℂ → FilledPoint Γ} (hf : Continuous F)
    (ho : ∀ z, F z ∈ range (oldPoint Γ)) (hp : Function.Periodic F Ω)
    {P : ℝ → ℍ} (hc : Continuous P) {B : ℝ → ℂ} (hb : Continuous B)
    (he : ∀ s, F (B s) = oldPoint Γ (π₀ (P s))) :
    ∃ b : Γ, ∀ s t : ℝ, ∀ n : ℕ, B t = B s + (n : ℂ) * Ω →
      P t = ((b ^ n : Γ) : SL₂) • P s := by
  let V := (oldInclusionPartial Γ).symm ∘ F
  have hV (z) : oldPoint Γ (V z) = F z := by
    obtain ⟨q,hq⟩ := ho z
    simp only [V,Function.comp_apply,← hq,oldPartial_symm_oldPoint]
  have hv : Continuous V := (oldPoint_isOpenEmbedding Γ).isInducing.continuous_iff.mpr
    (show Continuous (oldPoint Γ ∘ V) from (funext hV : oldPoint Γ ∘ V = F).symm ▸ hf)
  have hπ := OrbitSurface.projection_isCoveringMap Γ
  have hh (s) : π₀ (P s) = V (B s) := Sum.inl.inj ((he s).symm.trans (hV _).symm)
  obtain ⟨K,⟨hk,hl⟩,_⟩ := hπ.existsUnique_continuousMap_lifts ⟨V,hv⟩ (B 0) (P 0) (hh 0)
  have heq : K ∘ B = P := hπ.eq_of_comp_eq (K.continuous.comp hb) hc
    (funext fun s => (congrFun hl (B s)).trans (hh s).symm) 0 hk
  have hu (z) : π₀ (K z) = V z := congrFun hl z
  have hv' (z) : π₀ (K z) = π₀ (K (z + Ω)) := by
    rw [hu,hu,show V (z + Ω) = V z by simp only [V,Function.comp_apply,hp z]]
  obtain ⟨b,h₀⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp (hv' 0)
  have h₁ : (fun z => (b : SL₂) • K z) = fun z => K (z + Ω) :=
    hπ.eq_of_comp_eq ((isometry_smul ℍ (b : SL₂)).continuous.comp K.continuous)
      (K.continuous.comp (continuous_id.add continuous_const))
      (funext fun z => (OrbitSurface.projection_smul Γ b (K z)).trans (hv' z)) 0 h₀
  have step (n : ℕ) (z : ℂ) : K (z + (n : ℂ) * Ω) = (b ^ n : Γ) • K z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,← congrFun h₁,ih,pow_succ',mul_smul]
      rfl
  refine ⟨b,fun s t n ht => ?_⟩
  rw [← heq,Function.comp_apply,Function.comp_apply,ht]
  exact step n (B s)

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
