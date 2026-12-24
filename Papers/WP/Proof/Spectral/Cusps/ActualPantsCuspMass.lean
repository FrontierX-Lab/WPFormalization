import Papers.WP.Proof.Spectral.Cusps.PantsCuspAnchor
import Papers.WP.Proof.Spectral.Cusps.ShortCutQuarterCusp
import Papers.WP.Proof.Geometry.ActualFiniteCutGaussBonnet

/-! Application of the exact cusp anchor to the original weak Neumann
form, with the actual finite cut area and original cusp subtail of (14.15). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "I₀" => pieceDomain_interior_nonempty Δ F z hz
local notation "A" => canonicalArea Γ C
local notation "H[" c "]" => Subtype.val ⁻¹' cuspClassRegionAt Γ (Real.arsinh (1/8)) c

/-- The numerical cusp anchor in (14.15) is an estimate in the SAME
original weak Neumann energy and physical area. Its input from (14.14)
is the actual centered-mass bound for the original function. -/
theorem actual_finiteCut_pants_cusp_mass_le_neumannEnergy
    (hEuler : finiteCutBettiEuler Δ hf F hs hd z hz = -1)
    (hShort : ∀ q ∈ F, Classes.length Δ q < 1/2) (c : ParabolicCuspClass Γ)
    (u : Space Γ C → ℂ) (hu : MemLp u 2 A)
    (hE : neumannFormEnergy Γ C I₀ (hu.toLp u) ≠ ⊤)
    (hZero : (∫ x in H[c], u x ∂A) = 0)
    (hGap : quotientCenteredSquareMass Γ C u (⨍ x, u x ∂A) ≤
      4 * neumannFormEnergy Γ C I₀ (hu.toLp u)) :
    (∫ x, ‖u x‖ ^ 2 ∂A) ≤ 4 * (1 + 8 * Real.pi) *
      (neumannFormEnergy Γ C I₀ (hu.toLp u)).toReal := by
  let μ := A
  let E := neumannFormEnergy Γ C I₀ (hu.toLp u)
  let m := ⨍ x, u x ∂μ
  let V := ∫ x, ‖u x - m‖ ^ 2 ∂μ
  have hArea : μ univ = ENNReal.ofReal (2 * Real.pi) := by
    have h := finiteCut_area_betti_euler Δ hf F hs hd z hz
    rw [hEuler] at h
    change μ univ = _ at h
    convert h using 1
    norm_num
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr (hArea.trans_ne ENNReal.ofReal_ne_top)⟩
  have hM : μ.real univ = 2 * Real.pi := by
    rw [measureReal_def,hArea,ENNReal.toReal_ofReal (by positivity)]
  have hH : μ.real H[c] = 1/4 := by
    have h := (finiteCut_quarter_cusp_area_of_short_cut Δ F z hz hf hs hd hShort c).2
    change μ H[c] = ENNReal.ofReal (1/4) at h
    rw [measureReal_def,h,ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/4)]
  have hAnchor : (∫ x, ‖u x‖ ^ 2 ∂μ) ≤ (1 + 8 * Real.pi) * V :=
    pants_cusp_anchor_square_mass μ hu hM H[c] hH hZero
  have hCentered : Integrable (fun x => ‖u x - m‖ ^ 2) μ :=
    (hu.sub (memLp_const m)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hV : ENNReal.ofReal V = quotientCenteredSquareMass Γ C u (⨍ x, u x ∂A) :=
    ofReal_integral_eq_lintegral_ofReal hCentered (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hBound : V ≤ 4 * E.toReal := by
    have hFin : 4 * E ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hE
    have h := ENNReal.toReal_mono hFin (hV.trans_le hGap)
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),ENNReal.toReal_mul] at h
    simpa using h
  refine hAnchor.trans ?_
  calc
    _ ≤ (1 + 8 * Real.pi) * (4 * E.toReal) := mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = _ := by ring

end WP.V5.Spectral.ShortPantsResidual
