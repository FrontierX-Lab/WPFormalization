import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialNorm
import Papers.WP.Proof.Geometry.ActualPieceCollarIncidence.ActualPieceTrimmedMassPositive

/-! TRUE masked measure transport identifies each ambient core-cell mass
with its original caller mass, before applying the proved per-piece lower
bound. The actual L2 trial map is therefore injective; positivity is proved
from the original geometry, not added as a vertex-mass field. -/

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
open ConvexDomain

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))

theorem actual_factory_mask_mass_eq (v : Components Gamma F)
    (K : Set (OrbitSurface Gamma)) (hK : MeasurableSet K) :
    canonicalArea (pieceGroup Gamma F (lift Gamma F v)) (pieceDomain Gamma F (lift Gamma F v))
      ((closedPieceAmbientMap Gamma F (lift Gamma F v)) ⁻¹' K) =
      OrbitSurface.area Gamma (componentImage Gamma F v ∩ K) := by
  rw [(actual_closed_cut_measurePreserving Gamma F _ (lift_mem Gamma F v)).measure_preimage
    hK.nullMeasurableSet, Measure.restrict_apply hK]
  exact congrArg (OrbitSurface.area Gamma) (inter_comm _ _)

variable (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
        (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

include hs hd in
theorem actual_factory_trimmed_cell_mass_real_pos (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (b : ℝ) (hb0 : 0 ≤ b) (hb : ∀ c ∈ F, Classes.length Gamma c < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (v : Components Gamma F) :
    0 < (OrbitSurface.area Gamma
      (componentImage Gamma F v ∩ actualTrimmedAmbient Gamma F b)).toReal := by
  let : IsFiniteMeasure (OrbitSurface.area Gamma) := ⟨lt_top_iff_ne_top.mpr hf⟩
  have hpos := actual_piece_trimmed_mass_pos Gamma F hs hd (lift Gamma F v)
    (lift_mem Gamma F v) hf b hb0 hb hsmall
  rw [actual_factory_mask_mass_eq Gamma F v _ (actualTrimmedAmbient_measurable Gamma F b)] at hpos
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

theorem actualGlobalStarTrial_physical_L2_injective (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (b : ℝ) (hb0 : 0 ≤ b) (hb : ∀ c ∈ F, Classes.length Gamma c < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    let R := fun c : F => physicalTrimmingRadius (Classes.length Gamma c) b
    let hR := fun c : F => physicalTrimmingRadius_pos _ b (Classes.length_pos Gamma c.val)
      (hb c.val c.property)
    Function.Injective (actualGlobalStarTrialL2Map Gamma F hs hd hf R hR) := by
  classical
  let := finite_components Gamma F hf hs hd
  let := Fintype.ofFinite (Components Gamma F)
  dsimp only
  intro a d heq
  let R := fun c : F => physicalTrimmingRadius (Classes.length Gamma c) b
  let hR := fun c : F => physicalTrimmingRadius_pos _ b (Classes.length_pos Gamma c.val)
    (hb c.val c.property)
  have hz : actualGlobalStarTrialL2Map Gamma F hs hd hf R hR (a - d) = 0 := by
    rw [map_sub, heq, sub_self]
  have hnorm := actualGlobalStarTrial_trimmed_norm_lower Gamma F hs hd hf b hb (a - d)
  dsimp only at hnorm
  rw [hz, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hnorm
  funext v
  have hm (w : Components Gamma F) : 0 <
      (OrbitSurface.area Gamma
        (componentImage Gamma F w ∩ actualTrimmedAmbient Gamma F b)).toReal :=
    actual_factory_trimmed_cell_mass_real_pos Gamma F hs hd hf b hb0 hb hsmall w
  have hterm := (Finset.single_le_sum (fun w _ => mul_nonneg (hm w).le (sq_nonneg (‖(a - d) w‖)))
    (Finset.mem_univ v)).trans hnorm
  have hsquare : ‖(a - d) v‖ ^ 2 = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right hterm (hm v)) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsquare))

end WP.V5.Stage1.FermiCollar
