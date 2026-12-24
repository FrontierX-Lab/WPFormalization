import Papers.WP.Proof.Geometry.ActualFilledNormal.VisibleCapPairing

/-! The old physical seam determines the whole actual filled cap map.
In the original stock chart two perpendicular seam points determine its
real linear map, including its orientation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.Geometry.HyperbolicModel
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.FilledCapWeight
open WP.V5.Spectral.CuspEuclideanArea WP.V5.Spectral.CuspPhysicalArea
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.UniformCusps

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance uniqueFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance uniqueFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance uniqueSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance uniqueSecondFree : IsCancelSMul D.lift.group ℍ := D.free

/-- No independent choice of phase or reflection remains once the same
actual old seam is matched pointwise by two maps of the same labelled cap. -/
theorem stock_linear_eq_of_eqOn_actual_seam
    (j : Fin C.atlas.count) (k : Fin D.atlas.count) (L₁ L₂ : ℂ ≃ₗᵢ[ℝ] ℂ)
    (h : EqOn (actualStockCuspMap C D j k L₁) (actualStockCuspMap C D j k L₂)
      (filledHeightCircle C j actualCapSeamHeight)) : L₁ = L₂ := by
  let A := centerFilledChart C.lift.group (sourceCuspEquiv C j)
  let B := centerFilledChart D.lift.group (sourceCuspEquiv D k)
  let Y := uniformHeight normInnerCut
  let x (θ : ℝ) := oldPoint C.lift.group (heightPoint C j θ actualCapSeamHeight)
  have hX (θ : ℝ) : x θ ∈ filledHeightCircle C j actualCapSeamHeight := mem_range_self θ
  have hOld (θ : ℝ) : heightPoint C j θ actualCapSeamHeight = projectedPhysical C j Y (θ,0) := by
    unfold heightPoint projectedPhysical
    rw [physicalPoint_upperPoint _ _ (by simpa [Y] using uniform_height_pos normInnerCut normInnerCut_pos)]
    simp only [add_zero,actualCapSeamHeight,Y]
  obtain ⟨c,hc,hChart⟩ := actual_full_stock_center_weight C j
  have hCoord (θ : ℝ) : A (x θ) = (capRadius:ℂ)*expPhysical (θ,0)*c := by
    obtain ⟨v,hv,hV,_⟩ := hChart θ 0 (by simpa [actualCapSeamHeight] using actualCapSeamHeight_in_stock)
    change A (oldPoint C.lift.group (heightPoint C j θ actualCapSeamHeight)) = _
    rw [hOld θ,hV,centerFilledChart_on_disk]
    exact hv
  have hAgree (θ : ℝ) : L₁ (A (x θ)) = L₂ (A (x θ)) := by
    have hS := filledHeightCircle_subset_stock_chart C j actualCapSeamHeight actualCapSeamHeight_in_stock (hX θ)
    refine (actualStockCuspMap_chart_apply C D j k L₁ (x θ) hS).symm.trans ?_
    exact (congrArg B (h (hX θ))).trans (actualStockCuspMap_chart_apply C D j k L₂ (x θ) hS)
  let u : ℂ := (capRadius : ℂ) * c
  have huNe : u ≠ 0 := mul_ne_zero (by exact_mod_cast capRadius_positive.ne') (norm_ne_zero_iff.mp (hc ▸ one_ne_zero))
  have hZero : expPhysical (0,0) = 1 := by rw [expPhysical_eq]; simp
  have hQuarter : expPhysical (1/4,0) = Complex.I := by
    rw [expPhysical_eq]
    simp only [mul_zero,Real.exp_zero,Complex.ofReal_one,one_mul]
    rw [show 2*Real.pi*(1/4) = Real.pi/2 by ring]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hU := hAgree 0
  rw [hCoord 0,hZero,mul_one] at hU
  have hI := hAgree (1/4)
  rw [hCoord (1/4),hQuarter,show (capRadius:ℂ)*Complex.I*c = Complex.I*u by dsimp only [u];ring] at hI
  ext z
  let w := z/u
  have hZ : (w.re : ℝ) • u + (w.im : ℝ) • (Complex.I*u) = z := by
    change (w.re : ℂ) * u + (w.im : ℂ) * (Complex.I*u) = z
    calc
      _ = ((w.re:ℂ) + (w.im:ℂ)*Complex.I) * u := by ring
      _ = w*u := by rw [Complex.re_add_im]
      _ = z := div_mul_cancel₀ z huNe
  rw [← hZ,L₁.map_add,L₂.map_add,L₁.map_smul,L₂.map_smul,L₁.map_smul,L₂.map_smul,hU,hI]

end WP.V5.Spectral.ActualFilledNormal
