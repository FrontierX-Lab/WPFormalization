import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPositiveMarkedProfileTransport
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedPrimitiveStability
import Papers.WP.Proof.Geometry.BoundaryOutsidePingPong
import Papers.WP.Proof.Spectral.Funnel.PingPong.ParabolicComplexAction

/-! The sign of the stable marked area is determined by the retained
side of the actual wall. Original parabolic translates supply a retained
point in the physical exterior of the marked semicircle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates ConvexDomain
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.PrimitiveBlocks WP.V5.Spectral.FunnelWaistBorel
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Spectral.SchulzeExact

/-- The analytic stable frame and the original marked element in the
source group use exactly the same literal matrix at every waist. -/
theorem original_marked_pinching_word_readout (s : ℝ≥0) :
    ((originalWordEquiv s (markedUnitBlock true) : sourceGroup s) : SL(2, ℝ)) =
      literalPinchingMarkedWord (s : ℝ) := by
  rw [originalWordEquiv_val,wordMatrix]
  simp [markedUnitBlock,blockElement,sourceHom,sourceGenerator,literalPinchingMarkedWord]

/-- The two stable period coordinates cover the entire original
positive complete cyclic plane before quotienting by its periods. -/
theorem surjective_literal_positive_pinching_cell (s : ℝ) (hs : 0 < s) :
    Function.Surjective (fun q : ℝ × ℝ => literalPositivePinchingPoint s hs q.1 q.2) := by
  intro z
  let P := literalPositivePinchingFermiFrame s hs
  let v := fermiCoordinates (P⁻¹ • z)
  refine ⟨(s * Real.sinh v.1,v.2 / s),?_⟩
  change P • fermiPoint (Real.arsinh (s * Real.sinh v.1 / s)) (s * (v.2 / s)) = z
  rw [mul_div_cancel_left₀ _ hs.ne',Real.arsinh_sinh,mul_div_cancel₀ _ hs.ne']
  have hF : fermiPoint v.1 v.2 = P⁻¹ • z := fermiPoint_coordinates _
  rw [hF,smul_inv_smul]

private theorem original_positive_marked_stable_real_sign (s : ℝ) (hs : 0 < s) (a t : ℝ) :
    let P := literalPositivePinchingFermiFrame s hs
    let z := literalPositivePinchingPoint s hs a t
    ((P⁻¹ • z).re = 0 ↔ a = 0) ∧
      ((P⁻¹ • z).re < 0 ↔ a < 0) ∧ (0 < (P⁻¹ • z).re ↔ 0 < a) := by
  intro P z
  have hz : P⁻¹ • z = fermiPoint (Real.arsinh (a/s)) (s*t) := inv_smul_smul P _
  have hy : 0 < (P⁻¹ • z).im := (P⁻¹ • z).im_pos
  have hSlope : (P⁻¹ • z).re / (P⁻¹ • z).im = a/s := by
    rw [hz,fermiPoint_slope,Real.sinh_arsinh]
  have hReal : (P⁻¹ • z).re = ((P⁻¹ • z).im / s) * a := by
    calc
      _ = ((P⁻¹ • z).re / (P⁻¹ • z).im) * (P⁻¹ • z).im :=
        (div_mul_cancel₀ _ hy.ne').symm
      _ = _ := by rw [hSlope]; ring
  rw [hReal]
  have hK : 0 < (P⁻¹ • z).im / s := div_pos hy hs
  refine ⟨by simp only [mul_eq_zero,hK.ne',false_or],?_,mul_pos_iff_of_pos_left hK⟩
  exact ⟨fun h => lt_of_not_ge (fun h' => h.not_ge (mul_nonneg hK.le h')),
    mul_neg_of_pos_of_neg hK⟩

/-- The literal stable Fermi frame and the original matrix's selected
axial conjugator have the same complete hyperbolic axis. -/
theorem original_positive_marked_stable_frame_axis (s : ℝ) (hs : 0 < s)
    (hA : 2 < |Matrix.trace (literalPinchingMarkedWord s).val|)
    (hLen : translationLength (literalPinchingMarkedWord s) = s) :
    range (conjugateAxis (literalPositivePinchingFermiFrame s hs)) =
      range (hyperbolicAxis (literalPinchingMarkedWord s) hA) := by
  let A := literalPinchingMarkedWord s
  let P := literalPositivePinchingFermiFrame s hs
  let Q := conjugator A hA
  ext z
  change z ∈ range (conjugateAxis P) ↔ z ∈ range (conjugateAxis Q)
  obtain ⟨⟨a,t⟩,rfl⟩ := surjective_literal_positive_pinching_cell s hs z
  dsimp only
  rw [frame_axis_iff,frame_axis_iff,(original_positive_marked_stable_real_sign s hs a t).1]
  have hAbs := original_positive_marked_stable_area_abs s hs hA hLen s (abs_of_pos hs) a t
  let x := literalPositivePinchingPoint s hs a t
  change |s * ((Q⁻¹ • x).re / (Q⁻¹ • x).im)| = |a| at hAbs
  have hZero : s * ((Q⁻¹ • x).re / (Q⁻¹ • x).im) = 0 ↔ (Q⁻¹ • x).re = 0 := by
    simp only [mul_eq_zero,hs.ne',false_or,div_eq_zero_iff,(Q⁻¹ • x).im_pos.ne',or_false]
  have he : |s * ((Q⁻¹ • x).re / (Q⁻¹ • x).im)| = 0 ↔ |a| = 0 := by rw [hAbs]
  rw [abs_eq_zero,abs_eq_zero,hZero] at he
  exact he.symm

/-- A single original retained interior point fixes the sign along the
whole marked cyclic plane. -/
theorem original_positive_marked_wall_side_of_retained
    (s : ℝ) (hs : 0 < s) (hA : 2 < |Matrix.trace (literalPinchingMarkedWord s).val|)
    (hLen : translationLength (literalPinchingMarkedWord s) = s)
    (C : Set ℍ) (hconv : GeodesicallyConvex C) (o : ℍ) (ho : o ∈ interior C)
    (i : BoundaryWall C)
    (hAxis : range (hyperbolicAxis (literalPinchingMarkedWord s) hA) = i.val)
    (b u : ℝ) (hb : 0 < b) (hRetained : literalPositivePinchingPoint s hs b u ∈ interior C)
    (a t : ℝ) :
    literalPositivePinchingPoint s hs a t ∈ wallOutside C o ho i ↔ a < 0 := by
  let P := literalPositivePinchingFermiFrame s hs
  let Q := wallFrame C o ho i
  let x := literalPositivePinchingPoint s hs b u
  have hPQ : range (conjugateAxis P) = range (conjugateAxis Q) :=
    (original_positive_marked_stable_frame_axis s hs hA hLen).trans
      (hAxis.trans (wallFrame_spec C o ho i).1.symm)
  have hPx : 0 < (P⁻¹ • x).re :=
    (original_positive_marked_stable_real_sign s hs b u).2.2.mpr hb
  have hQx : 0 < (Q⁻¹ • x).re := wall_interior_positive C hconv o ho i x hRetained
  let z := literalPositivePinchingPoint s hs a t
  have he := same_axis_positive_negative_iff P Q hPQ x hPx hQx z
  exact he.symm.trans (original_positive_marked_stable_real_sign s hs a t).2.1

set_option maxHeartbeats 650000 in
-- The positive parabolic translation sends an actual interior lift to another interior lift.
/-- The original first parabolic gives a retained interior point for the
whole positive source. The explicit semicircle criterion then fixes the
marked exterior sign, even for a locally chosen standard collar. -/
theorem original_positive_marked_wall_side_of_parabolic
    (s : ℝ) (hs : 0 < s) (hA : 2 < |Matrix.trace (literalPinchingMarkedWord s).val|)
    (hLen : translationLength (literalPinchingMarkedWord s) = s)
    (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (hconv : GeodesicallyConvex C) (hInv : Invariant Γ C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C)
    (hAxis : range (hyperbolicAxis (literalPinchingMarkedWord s) hA) = i.val)
    (hParabolic : parabolicA (2 * Real.cosh (s / 4)) ∈ Γ)
    (hCircle : ∀ b u : ℝ,
      let w := 2 * Real.cosh (s / 4)
      let z := literalPositivePinchingPoint s hs b u
      w^2 / 4 - 1 < (z.re - w / 2)^2 + z.im^2 ↔ 0 < b)
    (a t : ℝ) :
    literalPositivePinchingPoint s hs a t ∈ wallOutside C o ho i ↔ a < 0 := by
  let w := 2 * Real.cosh (s / 4)
  have hw : 0 < w := by dsimp only [w]; positivity
  let A : Γ := ⟨parabolicA w,hParabolic⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((w + |o.re|) / w)
  have hn' : w + |o.re| < (n : ℝ) * w := (div_lt_iff₀ hw).mp hn
  let T := (((A^n : Γ) : SL(2, ℝ)))
  let x : ℍ := T • o
  have hTop : IsOpen ((fun y : ℍ => T • y) '' interior C) :=
    (Homeomorph.smul T : ℍ ≃ₜ ℍ).isOpenMap _ isOpen_interior
  have hSub : (fun y : ℍ => T • y) '' interior C ⊆ C := by
    rintro _ ⟨y,hy,rfl⟩
    exact hInv (A^n) y (interior_subset hy)
  have hx : x ∈ interior C := interior_maximal hSub hTop ⟨o,ho,rfl⟩
  have hT : T = parabolicA ((n : ℝ) * w) := by
    change ((A^n : Γ) : SL(2, ℝ)) = _
    rw [Subgroup.coe_pow]
    change parabolicA w ^ n = _
    rw [← zpow_natCast,FunnelWordProof.parabolicA_zpow,Int.cast_natCast]
  have hReal : x.re = o.re + (n : ℝ) * w := by
    have he := congrArg Complex.re (parabolicA_coe_smul ((n : ℝ) * w) o)
    simpa only [x,hT,Complex.add_re,Complex.ofReal_re,UpperHalfPlane.coe_re] using he
  have hLarge : w < x.re := by rw [hReal]; linarith only [hn',neg_abs_le o.re]
  have hCircle' : w^2 / 4 - 1 < (x.re - w / 2)^2 + x.im^2 := by
    have h := mul_pos (show 0 < x.re-w from sub_pos.mpr hLarge)
      (show 0 < x.re from hw.trans hLarge)
    nlinarith only [h,sq_nonneg x.im]
  obtain ⟨⟨b,u⟩,hb⟩ := surjective_literal_positive_pinching_cell s hs x
  have hMatch : literalPositivePinchingPoint s hs b u = x := hb
  have hb' : 0 < b := (hCircle b u).mp (by rwa [hMatch])
  exact original_positive_marked_wall_side_of_retained s hs hA hLen C hconv o ho i hAxis
    b u hb' (hMatch.symm ▸ hx) a t

end WP.V5.Spectral.SchulzeExact
