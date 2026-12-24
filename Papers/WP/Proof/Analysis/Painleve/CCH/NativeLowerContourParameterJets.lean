import Papers.WP.Proof.Analysis.Painleve.CCH.NativeLowerContourPeriod

/-! Parameter jets and joint continuity of the same two actual pieces.
Bool only selects the original line/arc; it introduces no replacement lift. -/
noncomputable section
namespace WP.Analysis.PainleveNativeLowerContour
open Complex Set Filter PainleveNativeElliptic
open scoped Topology

def lowerPieceCoordinate (arc : Bool) : ℂ → ℂ :=
  if arc then lowerArcCoordinate else lowerLineCoordinate

def lowerPieceVelocity (arc : Bool) : ℂ → ℂ :=
  if arc then lowerArcVelocity else lowerLineVelocity

def lowerPieceRoot (arc : Bool) (s : ℂ) : ℂ → ℂ :=
  if arc then lowerArcRoot s else lowerLineRoot s

lemma lowerContourDomain_open : IsOpen lowerContourDomain :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt continuous_norm continuous_const)

lemma lowerPieceRoot_square (arc : Bool) (s : ℂ) (t : ℝ) :
    lowerPieceRoot arc s (t : ℂ) ^ 2 = nativeCubic (lowerPieceCoordinate arc (t : ℂ)) s := by
  cases arc
  · exact lowerLineRoot_square s t
  · exact lowerArcRoot_square s t

lemma lowerPieceRoot_ne_zero (arc : Bool) {s : ℂ} (hs : s ∈ lowerContourDomain) (t : ℝ) :
    lowerPieceRoot arc s (t : ℂ) ≠ 0 := by
  cases arc
  · exact lowerLineRoot_ne_zero hs t
  · exact lowerArcRoot_ne_zero hs t

lemma lowerPieceRoot_real_analytic (arc : Bool) {s : ℂ}
    (hs : s ∈ lowerContourDomain) (t : ℝ) :
    AnalyticAt ℂ (lowerPieceRoot arc s) (t : ℂ) := by
  cases arc
  · exact lowerLineRoot_real_analytic hs t
  · exact lowerArcRoot_real_analytic hs t

lemma lowerPieceRoot_real_continuous (arc : Bool) {s : ℂ} (hs : s ∈ lowerContourDomain) :
    Continuous (fun t : ℝ => lowerPieceRoot arc s (t : ℂ)) := by
  cases arc
  · exact lowerLineRoot_real_continuous hs
  · exact lowerArcRoot_real_continuous hs

lemma lowerPiece_hasDerivAt (arc : Bool) (z : ℂ) :
    HasDerivAt (lowerPieceCoordinate arc) (lowerPieceVelocity arc z) z := by
  cases arc
  · exact lowerLine_hasDerivAt z
  · exact lowerArc_hasDerivAt z

lemma lowerPieceVelocity_real_continuous (arc : Bool) :
    Continuous (fun t : ℝ => lowerPieceVelocity arc (t : ℂ)) := by
  cases arc
  · exact continuous_const
  · exact lowerArcVelocity_real_continuous

lemma lowerLineRoot_joint_continuous :
    ContinuousOn (fun p : ℂ × ℝ => lowerLineRoot p.1 (p.2 : ℂ))
      (lowerContourDomain ×ˢ Icc (0 : ℝ) 1) := by
  have hu : Continuous (fun p : ℂ × ℝ => lowerLineCoordinate (p.2 : ℂ)) :=
    lowerLineCoordinate_real_continuous.comp continuous_snd
  have hF : Continuous (fun p : ℂ × ℝ => nativeCubic (lowerLineCoordinate (p.2 : ℂ)) p.1) :=
    (((hu.pow 3).div_const 3).add (hu.pow 2)).add continuous_fst
  have hsqrt : ContinuousOn (fun p : ℂ × ℝ =>
      sqrt (nativeCubic (lowerLineCoordinate (p.2 : ℂ)) p.1))
      (lowerContourDomain ×ˢ Icc (0 : ℝ) 1) :=
    Complex.continuousOn_sqrt.comp hF.continuousOn (fun p hp =>
      Or.inr (by rw [lowerLine_cubic_im]; exact hp.1.1.ne'))
  exact hsqrt.neg

lemma lowerArcReferenceRoot_real_continuous :
    Continuous (fun t : ℝ => lowerArcReferenceRoot (t : ℂ)) := by
  have hw : Continuous (fun t : ℝ => lowerArcAuxRadicand (t : ℂ)) := by
    unfold lowerArcAuxRadicand
    fun_prop
  have hsqrt : Continuous (fun t : ℝ => sqrt (lowerArcAuxRadicand (t : ℂ))) :=
    continuous_iff_continuousAt.mpr fun t =>
      (Complex.continuousAt_sqrt (Or.inl (lowerArcAuxRadicand_real_pos t).le)).comp
        (f := fun t : ℝ => lowerArcAuxRadicand (t : ℂ)) hw.continuousAt
  have he : Continuous (fun t : ℝ => exp (-((Real.pi : ℂ) * I) * (t : ℂ) / 2)) := by
    fun_prop
  exact (lowerArcCoordinate_real_continuous.neg.mul (he.mul hsqrt)).div_const _

lemma lowerArcRoot_joint_continuous :
    ContinuousOn (fun p : ℂ × ℝ => lowerArcRoot p.1 (p.2 : ℂ))
      (lowerContourDomain ×ˢ Icc (0 : ℝ) 1) := by
  have hu : Continuous (fun p : ℂ × ℝ => lowerArcCoordinate (p.2 : ℂ)) :=
    lowerArcCoordinate_real_continuous.comp continuous_snd
  have hF : Continuous (fun p : ℂ × ℝ => nativeCubic (lowerArcCoordinate (p.2 : ℂ)) p.1) :=
    (((hu.pow 3).div_const 3).add (hu.pow 2)).add continuous_fst
  have hG : Continuous (fun p : ℂ × ℝ => nativeCubic (lowerArcCoordinate (p.2 : ℂ)) 0) :=
    (((hu.pow 3).div_const 3).add (hu.pow 2)).add continuous_const
  have hq : Continuous (fun p : ℂ × ℝ => lowerArcRatio p.1 (p.2 : ℂ)) :=
    hF.div hG (fun p => lowerArc_cubic_zero_ne_zero p.2)
  have hsqrt : ContinuousOn (fun p : ℂ × ℝ => sqrt (lowerArcRatio p.1 (p.2 : ℂ)))
      (lowerContourDomain ×ˢ Icc (0 : ℝ) 1) :=
    Complex.continuousOn_sqrt.comp hq.continuousOn (fun p hp =>
      Or.inl (lt_trans (by norm_num) (lowerArcRatio_real_lower hp.1 p.2)))
  exact (lowerArcReferenceRoot_real_continuous.comp continuous_snd).continuousOn.mul hsqrt

lemma lowerPieceRoot_joint_continuous (arc : Bool) :
    ContinuousOn (fun p : ℂ × ℝ => lowerPieceRoot arc p.1 (p.2 : ℂ))
      (lowerContourDomain ×ˢ Icc (0 : ℝ) 1) := by
  cases arc
  · exact lowerLineRoot_joint_continuous
  · exact lowerArcRoot_joint_continuous

lemma lowerPieceRoot_parameter_analytic (arc : Bool) {s : ℂ}
    (hs : s ∈ lowerContourDomain) (t : ℝ) :
    AnalyticAt ℂ (fun q => lowerPieceRoot arc q (t : ℂ)) s := by
  cases arc
  · have hF : AnalyticAt ℂ (fun q => nativeCubic (lowerLineCoordinate (t : ℂ)) q) s := by
      unfold nativeCubic
      fun_prop
    have hsl : nativeCubic (lowerLineCoordinate (t : ℂ)) s ∈ slitPlane :=
      Or.inr (by rw [lowerLine_cubic_im]; exact hs.1.ne')
    exact ((differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ hsl).comp
      (f := fun q => nativeCubic (lowerLineCoordinate (t : ℂ)) q) hF).neg
  · have hq : AnalyticAt ℂ (fun q => lowerArcRatio q (t : ℂ)) s := by
      unfold lowerArcRatio nativeCubic
      fun_prop
    have hsl : lowerArcRatio s (t : ℂ) ∈ slitPlane :=
      Or.inl (lt_trans (by norm_num) (lowerArcRatio_real_lower hs t))
    exact analyticAt_const.mul
      ((differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ hsl).comp
        (f := fun q => lowerArcRatio q (t : ℂ)) hq)

/-- Both actual sheets satisfy the same parameter jet, with their actual sign. -/
theorem lowerPieceRoot_parameter_hasDerivAt (arc : Bool) {s : ℂ}
    (hs : s ∈ lowerContourDomain) (t : ℝ) :
    HasDerivAt (fun q => lowerPieceRoot arc q (t : ℂ))
      (1 / (2 * lowerPieceRoot arc s (t : ℂ))) s := by
  have hR := (lowerPieceRoot_parameter_analytic arc hs t).differentiableAt.hasDerivAt
  have hF : HasDerivAt (fun q => nativeCubic (lowerPieceCoordinate arc (t : ℂ)) q) 1 s := by
    convert (((hasDerivAt_const s ((lowerPieceCoordinate arc (t : ℂ)) ^ 3 / 3)).add
      (hasDerivAt_const s ((lowerPieceCoordinate arc (t : ℂ)) ^ 2))).add
        (hasDerivAt_id s)) using 1
    · rfl
    · norm_num
  have he : 2 * lowerPieceRoot arc s (t : ℂ) *
      deriv (fun q => lowerPieceRoot arc q (t : ℂ)) s = 1 := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (hR.pow 2).unique (hF.congr_of_eventuallyEq
        (Eventually.of_forall (fun q => lowerPieceRoot_square arc q t)))
  have hd : deriv (fun q => lowerPieceRoot arc q (t : ℂ)) s =
      1 / (2 * lowerPieceRoot arc s (t : ℂ)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) (lowerPieceRoot_ne_zero arc hs t))).mpr
    linear_combination he
  rwa [hd] at hR

lemma lowerPieceRoot_parameter_inverse_hasDerivAt (arc : Bool) {s : ℂ}
    (hs : s ∈ lowerContourDomain) (t : ℝ) :
    HasDerivAt (fun q => 1 / lowerPieceRoot arc q (t : ℂ))
      (-1 / (2 * lowerPieceRoot arc s (t : ℂ) ^ 3)) s := by
  have hh := (hasDerivAt_const s (1 : ℂ)).div
    (lowerPieceRoot_parameter_hasDerivAt arc hs t) (lowerPieceRoot_ne_zero arc hs t)
  convert hh using 1
  field_simp [lowerPieceRoot_ne_zero arc hs t]
  ring

theorem lowerPieceRoot_parameter_second_hasDerivAt (arc : Bool) {s : ℂ}
    (hs : s ∈ lowerContourDomain) (t : ℝ) :
    HasDerivAt (deriv (fun q => lowerPieceRoot arc q (t : ℂ)))
      (-1 / (4 * lowerPieceRoot arc s (t : ℂ) ^ 3)) s := by
  have hh := (lowerPieceRoot_parameter_inverse_hasDerivAt arc hs t).div_const 2
  have he : (-1 / (2 * lowerPieceRoot arc s (t : ℂ) ^ 3)) / 2 =
      -1 / (4 * lowerPieceRoot arc s (t : ℂ) ^ 3) := by ring
  rw [he] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [lowerContourDomain_open.mem_nhds hs] with q hq
  rw [(lowerPieceRoot_parameter_hasDerivAt arc hq t).deriv]
  ring

end WP.Analysis.PainleveNativeLowerContour
