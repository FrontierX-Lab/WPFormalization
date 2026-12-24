import Papers.WP.Proof.Spectral.Cusps.ActualCutCuspidalQuarter
import Papers.WP.Proof.Geometry.ActualCutRestrictionH1.ActualCutFormEnergy
import Papers.WP.Proof.Spectral.ActualSmoothL2.Support

/-! Summation of the short-pants mass estimate on disjoint actual
cut components, with the original closed-operator energy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set MeasureTheory Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Stage1.RegularizedHeat WP.V5.DenseSpectral

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable {ι : Type*} [Fintype ι] (z : ι → ℍ) (hz : ∀ i, z i ∈ cutOpen Δ F)

local notation "Γ[" i "]" => pieceGroup Δ F (z i)
local notation "C[" i "]" => pieceDomain Δ F (z i)
local notation "I[" i "]" => pieceDomain_interior_nonempty Δ F (z i) (hz i)
local notation "A[" i "]" => canonicalArea Γ[i] C[i]
local notation "Π[" i "]" => closedPieceAmbientMap Δ F (z i)
local notation "U[" i "]" => ambientComponentImage Δ F (z i)

/-- The sum in (14.16) uses local Neumann energies of the restrictions of
the SAME cuspidal function. The sole short-pants inequality still passed
in is the centered form gap (14.14), on each actual piece. -/
theorem actual_disjoint_pants_cuspidal_mass_le
    (hShort : ∀ q ∈ F, Classes.length Δ q < 1/2)
    (hEuler : ∀ i, finiteCutBettiEuler Δ hf F hs hd (z i) (hz i) = -1)
    (hDisj : Pairwise (Disjoint on fun i => U[i]))
    (D : Cusps.CuspAtlas Δ) (j : ι → Fin D.count) (c : ∀ i, ParabolicCuspClass Γ[i])
    (hj : ∀ i, CuspAtlasCount.cuspClass Δ D (j i) = finiteCutCuspClassMap Δ F (z i) (hz i) (c i))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Δ))
    (u : ActualPDE.Surface Δ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Δ u)
    (hcusp : hu.2.toLp u ∈ Cusps.cuspidalSubspace D)
    (hE : ActualDualEnergy.energy Δ hG (hu.2.toLp u) ≠ ⊤)
    (hGap : ∀ i, quotientCenteredSquareMass Γ[i] C[i] (u ∘ Π[i])
      (⨍ x, u (Π[i] x) ∂A[i]) ≤ 4 * neumannFormEnergy Γ[i] C[i] I[i]
        ((actual_closed_cut_memLp Δ F (z i) (hz i) hu.2).toLp (u ∘ Π[i]))) :
    (∫⁻ p in ⋃ i, U[i], ENNReal.ofReal (‖u p‖ ^ 2) ∂OrbitSurface.area Δ) ≤
      ENNReal.ofReal (4 * (1 + 8 * Real.pi)) * ActualDualEnergy.energy Δ hG (hu.2.toLp u) := by
  let en := ActualDualEnergy.energy Δ hG (hu.2.toLp u)
  let hc : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Δ u) UpperHalfPlane.upperHalfPlaneSet :=
    hu.1.of_le (by simp)
  let g := fun p => ENNReal.ofReal (complexSurfaceGradientDensity Δ u hc p)
  let m := fun p => ENNReal.ofReal (‖u p‖ ^ 2)
  let k := 4 * (1 + 8 * Real.pi)
  have hk : 0 ≤ k := by positivity
  have hg : Measurable g :=
    (continuous_complexSurfaceGradientDensity Δ u hc).measurable.ennreal_ofReal
  have hm : Measurable m := ((ActualSmoothL2.original_smooth_continuous Δ u hu).norm.pow 2).measurable.ennreal_ofReal
  have hU (i : ι) : MeasurableSet U[i] := (ambientComponentImage_open Δ F (z i)).measurableSet
  have hFull : en = ∫⁻ p, g p ∂OrbitSurface.area Δ :=
    actual_smooth_closed_energy_eq_surface_integral Δ hG u hu
  have hLoc (i : ι) : (∫⁻ p in U[i], m p ∂OrbitSurface.area Δ) ≤
      ENNReal.ofReal k * ∫⁻ p in U[i], g p ∂OrbitSurface.area Δ := by
    let uc := actual_closed_cut_memLp Δ F (z i) (hz i) hu.2
    let n := neumannFormEnergy Γ[i] C[i] I[i] (uc.toLp (u ∘ Π[i]))
    have hBound : n ≤ ∫⁻ p in U[i], g p ∂OrbitSurface.area Δ := by
      apply (actual_smooth_cut_restriction_form_bound Δ F (z i) (hz i) u hu).trans_eq
      rw [actual_cut_domain_gradient_energy_eq Δ F (z i) u hc,
        actual_closed_cut_lintegral Δ F (z i) (hz i) g hg]
    have hRestrict : (∫⁻ p in U[i], g p ∂OrbitSurface.area Δ) ≤ en := by
      rw [hFull]
      exact lintegral_mono' Measure.restrict_le_self le_rfl
    have hn : n ≠ ⊤ := ne_top_of_le_ne_top hE (hBound.trans hRestrict)
    have hZero := actual_finiteCut_cuspidal_quarter_cusp_integral_zero Δ hf F hs hd
      (z i) (hz i) hShort (c i) D (j i) (hj i) hu.2 hcusp
    have hMass := actual_finiteCut_pants_cusp_mass_le_neumannEnergy Δ hf F hs hd
      (z i) (hz i) (hEuler i) hShort (c i) (u ∘ Π[i]) uc hn hZero (hGap i)
    have hInt : Integrable (fun x => ‖u (Π[i] x)‖ ^ 2) A[i] :=
      uc.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    have hM : (∫⁻ p in U[i], m p ∂OrbitSurface.area Δ) =
        ENNReal.ofReal (∫ x, ‖u (Π[i] x)‖ ^ 2 ∂A[i]) := by
      rw [ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      exact (actual_closed_cut_lintegral Δ F (z i) (hz i) m hm).symm
    rw [hM]
    refine (ENNReal.ofReal_le_ofReal hMass).trans ?_
    rw [show 4 * (1 + 8 * Real.pi) = k from rfl, ENNReal.ofReal_mul hk,
      ENNReal.ofReal_toReal hn]
    exact mul_le_mul' le_rfl hBound
  change (∫⁻ p in ⋃ i, U[i], m p ∂OrbitSurface.area Δ) ≤ ENNReal.ofReal k * en
  rw [lintegral_iUnion hU hDisj, tsum_fintype]
  calc
    _ ≤ ∑ i, ENNReal.ofReal k * ∫⁻ p in U[i], g p ∂OrbitSurface.area Δ :=
      Finset.sum_le_sum fun i _ => hLoc i
    _ = ENNReal.ofReal k * ∫⁻ p in ⋃ i, U[i], g p ∂OrbitSurface.area Δ := by
      rw [lintegral_iUnion hU hDisj, tsum_fintype, Finset.mul_sum]
    _ ≤ ENNReal.ofReal k * en := by
      rw [hFull]
      exact mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)

end WP.V5.Spectral.ShortPantsResidual
