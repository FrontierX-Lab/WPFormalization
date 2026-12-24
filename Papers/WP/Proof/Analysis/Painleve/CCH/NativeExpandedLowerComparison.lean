import Papers.WP.Proof.Analysis.Painleve.CCH.NativeExpandedLowerJets

/-! The real expanding family has invariant actual r du and du/r integrals.
No Note9 polygon or paper-period identification is asserted here. -/
noncomputable section
namespace WP.Analysis.PainleveNativeExpandedLower
open Complex Set Filter MeasureTheory PainleveNativeElliptic PainleveNativeLowerContour
open PainleveNativeContourVariation
open scoped Topology

def expandedWeightVelocity (x : ℝ) : ℝ :=
  2 * Real.sin (Real.pi * x / 2) * Real.cos (Real.pi * x / 2) * (Real.pi / 2)

def expandedPiece (arc : Bool) (x p : ℝ) : ℂ :=
  if arc then expandedArc x p else expandedLine x p

def expandedRoot (arc : Bool) (s : ℂ) (x p : ℝ) : ℂ :=
  if arc then expandedArcRoot s x p else expandedLineRoot s x p

def expandedPieceP (arc : Bool) (x p : ℝ) : ℂ :=
  if arc then (expandedRadius x : ℂ) * (-((Real.pi : ℂ) * I)) * lowerArcPhase p
  else ((expandedB x - expandedA x : ℝ) : ℂ)

def expandedPieceL (arc : Bool) (x p : ℝ) : ℂ :=
  if arc then ((3 / 2 * expandedWeightVelocity x : ℝ) : ℂ) +
    ((7 / 2 * expandedWeightVelocity x : ℝ) : ℂ) * lowerArcPhase p
  else ((-2 * expandedWeightVelocity x + 7 * expandedWeightVelocity x * p : ℝ) : ℂ)

def expandedPieceLP (arc : Bool) (x p : ℝ) : ℂ :=
  if arc then ((7 / 2 * expandedWeightVelocity x : ℝ) : ℂ) *
    (-((Real.pi : ℂ) * I)) * lowerArcPhase p
  else ((7 * expandedWeightVelocity x : ℝ) : ℂ)

lemma expandedWeight_hasDerivAt (x : ℝ) :
    HasDerivAt contourWeight (expandedWeightVelocity x) x := by
  have hh := ((((hasDerivAt_id x).const_mul Real.pi).div_const 2).sin).pow 2
  have he : (2 : ℝ) * Real.sin (Real.pi * x / 2) *
      (Real.cos (Real.pi * x / 2) * (Real.pi / 2)) = expandedWeightVelocity x := by
    unfold expandedWeightVelocity
    ring
  simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, he] at hh
  exact hh

lemma expanded_real_jets (x : ℝ) :
    HasDerivAt expandedA (-2 * expandedWeightVelocity x) x ∧
      HasDerivAt expandedB (5 * expandedWeightVelocity x) x ∧
      HasDerivAt expandedCenter (3 / 2 * expandedWeightVelocity x) x ∧
      HasDerivAt expandedRadius (7 / 2 * expandedWeightVelocity x) x := by
  have ha := (hasDerivAt_const x (-4 : ℝ)).sub ((expandedWeight_hasDerivAt x).const_mul 2)
  have hb := ((expandedWeight_hasDerivAt x).const_mul 5).const_add 1
  have hA : HasDerivAt expandedA (-2 * expandedWeightVelocity x) x := by
    convert ha using 1 <;> first | rfl | ring
  have hB : HasDerivAt expandedB (5 * expandedWeightVelocity x) x := by
    convert hb using 1
    rfl
  refine ⟨hA, hB, ?_, ?_⟩
  · convert (hA.add hB).div_const 2 using 1 <;> first | rfl | ring
  · convert (hB.sub hA).div_const 2 using 1 <;> first | rfl | ring

lemma expanded_coordinate_jets (arc : Bool) (x p : ℝ) :
    HasDerivAt (fun y => expandedPiece arc y p) (expandedPieceL arc x p) x ∧
      HasDerivAt (expandedPiece arc x) (expandedPieceP arc x p) p ∧
      HasDerivAt (fun y => expandedPieceP arc y p) (expandedPieceLP arc x p) x ∧
      HasDerivAt (expandedPieceL arc x) (expandedPieceLP arc x p) p := by
  have h := expanded_real_jets x
  have hphase := (lowerArcPhase_hasDerivAt (p : ℂ)).comp_ofReal
  cases arc
  · refine ⟨?_, ?_, ?_, ?_⟩
    · convert (h.1.add ((h.2.1.sub h.1).mul_const p)).ofReal_comp using 1
      · rfl
      · dsimp [expandedPieceL]
        push_cast
        ring
    · convert (((hasDerivAt_id p).const_mul (expandedB x - expandedA x)).const_add
        (expandedA x)).ofReal_comp using 1
      · rfl
      · dsimp [expandedPieceP, id]
        ring
    · convert (h.2.1.sub h.1).ofReal_comp using 1
      · rfl
      · dsimp [expandedPieceLP]
        push_cast
        ring
    · convert (((hasDerivAt_id p).const_mul (7 * expandedWeightVelocity x)).const_add
        (-2 * expandedWeightVelocity x)).ofReal_comp using 1
      · rfl
      · dsimp [expandedPieceLP, id]
        push_cast
        ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · convert h.2.2.1.ofReal_comp.add
        (h.2.2.2.ofReal_comp.mul_const (lowerArcPhase (p : ℂ))) using 1 <;> rfl
    · convert (hphase.const_mul (expandedRadius x : ℂ)).const_add
        (expandedCenter x : ℂ) using 1
      · rfl
      · dsimp [expandedPieceP]
        ring
    · convert h.2.2.2.ofReal_comp.mul_const
        ((-((Real.pi : ℂ) * I)) * lowerArcPhase (p : ℂ)) using 1
      · dsimp [expandedPieceP]
        funext y
        ring
      · dsimp [expandedPieceLP]
        push_cast
        ring
    · convert (hphase.const_mul ((7 / 2 * expandedWeightVelocity x : ℝ) : ℂ)).const_add
        ((3 / 2 * expandedWeightVelocity x : ℝ) : ℂ) using 1
      · rfl
      · dsimp [expandedPieceLP]
        ring

lemma expandedRoot_square (arc : Bool) (s : ℂ) (x p : ℝ) :
    expandedRoot arc s x p ^ 2 = nativeCubic (expandedPiece arc x p) s := by
  cases arc
  · exact expandedLineRoot_square s x p
  · exact expandedArcRoot_square s x p

lemma expandedRoot_ne_zero (arc : Bool) {s : ℂ} (hs : s ∈ lowerContourDomain) (x p : ℝ) :
    expandedRoot arc s x p ≠ 0 := by
  cases arc
  · exact expandedLineRoot_ne_zero hs x p
  · exact expandedArcRoot_ne_zero hs x p

lemma expandedRoot_comp_differentiable (arc : Bool) {s : ℂ} (hs : s ∈ lowerContourDomain)
    {a b : ℝ → ℝ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) :
    Differentiable ℝ (fun y => expandedRoot arc s (a y) (b y)) := by
  cases arc
  · exact expandedLineRoot_comp_differentiable hs ha hb
  · exact expandedArcRoot_comp_differentiable hs ha hb

lemma actualRoot_hasDerivAt_of_square {u r : ℝ → ℂ} {s d : ℂ} {x : ℝ}
    (hu : HasDerivAt u d x) (hr : DifferentiableAt ℝ r x) (hne : r x ≠ 0)
    (hsquare : ∀ y, r y ^ 2 = nativeCubic (u y) s) :
    HasDerivAt r ((u x ^ 2 + 2 * u x) * d / (2 * r x)) x := by
  have hh := actualRoot_square_tangent hu.differentiableAt hr hsquare
  rw [hu.deriv] at hh
  have he : deriv r x = (u x ^ 2 + 2 * u x) * d / (2 * r x) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hne)).mpr
    linear_combination hh
  rw [← he]
  exact hr.hasDerivAt

lemma expandedRoot_L_hasDerivAt (arc : Bool) {s : ℂ} (hs : s ∈ lowerContourDomain) (x p : ℝ) :
    HasDerivAt (fun y => expandedRoot arc s y p)
      ((expandedPiece arc x p ^ 2 + 2 * expandedPiece arc x p) * expandedPieceL arc x p /
        (2 * expandedRoot arc s x p)) x := by
  have hd : Differentiable ℝ (fun y => expandedRoot arc s y p) :=
    expandedRoot_comp_differentiable arc hs differentiable_id (differentiable_const p)
  exact actualRoot_hasDerivAt_of_square (u := fun y => expandedPiece arc y p)
    (r := fun y => expandedRoot arc s y p) (s := s) (x := x)
    (expanded_coordinate_jets arc x p).1
    (hd x) (expandedRoot_ne_zero arc hs x p) (fun y => expandedRoot_square arc s y p)

lemma expandedRoot_P_hasDerivAt (arc : Bool) {s : ℂ} (hs : s ∈ lowerContourDomain) (x p : ℝ) :
    HasDerivAt (expandedRoot arc s x)
      ((expandedPiece arc x p ^ 2 + 2 * expandedPiece arc x p) * expandedPieceP arc x p /
        (2 * expandedRoot arc s x p)) p := by
  have hd : Differentiable ℝ (expandedRoot arc s x) :=
    expandedRoot_comp_differentiable arc hs (differentiable_const x) differentiable_id
  exact actualRoot_hasDerivAt_of_square (u := expandedPiece arc x)
    (r := expandedRoot arc s x) (s := s) (x := p)
    (expanded_coordinate_jets arc x p).2.1
    (hd p) (expandedRoot_ne_zero arc hs x p) (fun y => expandedRoot_square arc s x y)

def expandedRootL (arc : Bool) (s : ℂ) (x p : ℝ) : ℂ :=
  (expandedPiece arc x p ^ 2 + 2 * expandedPiece arc x p) * expandedPieceL arc x p /
    (2 * expandedRoot arc s x p)

def expandedRootP (arc : Bool) (s : ℂ) (x p : ℝ) : ℂ :=
  (expandedPiece arc x p ^ 2 + 2 * expandedPiece arc x p) * expandedPieceP arc x p /
    (2 * expandedRoot arc s x p)

def expandedForm (reciprocal arc : Bool) (s : ℂ) (x p : ℝ) : ℂ :=
  if reciprocal then expandedPieceP arc x p / expandedRoot arc s x p
  else expandedRoot arc s x p * expandedPieceP arc x p

def expandedFormL (reciprocal arc : Bool) (s : ℂ) (x p : ℝ) : ℂ :=
  if reciprocal then (expandedPieceLP arc x p * expandedRoot arc s x p -
    expandedPieceP arc x p * expandedRootL arc s x p) / expandedRoot arc s x p ^ 2
  else expandedRootL arc s x p * expandedPieceP arc x p +
    expandedRoot arc s x p * expandedPieceLP arc x p

def expandedFlux (reciprocal arc : Bool) (s : ℂ) (x p : ℝ) : ℂ :=
  if reciprocal then expandedPieceL arc x p / expandedRoot arc s x p
  else expandedRoot arc s x p * expandedPieceL arc x p

lemma expandedForm_L_hasDerivAt (reciprocal arc : Bool) {s : ℂ}
    (hs : s ∈ lowerContourDomain) (x p : ℝ) :
    HasDerivAt (fun y => expandedForm reciprocal arc s y p)
      (expandedFormL reciprocal arc s x p) x := by
  have hr := expandedRoot_L_hasDerivAt arc hs x p
  have hp := (expanded_coordinate_jets arc x p).2.2.1
  cases reciprocal
  · exact hr.mul hp
  · exact hp.div hr (expandedRoot_ne_zero arc hs x p)

lemma expandedFlux_P_hasDerivAt (reciprocal arc : Bool) {s : ℂ}
    (hs : s ∈ lowerContourDomain) (x p : ℝ) :
    HasDerivAt (expandedFlux reciprocal arc s x) (expandedFormL reciprocal arc s x p) p := by
  have hn := expandedRoot_ne_zero arc hs x p
  have hc := square_tangent_flux_coefficients (r := expandedRoot arc s x p)
    (rl := expandedRootL arc s x p) (rp := expandedRootP arc s x p)
    (ul := expandedPieceL arc x p) (up := expandedPieceP arc x p)
    (v := expandedPieceLP arc x p) (q := expandedPiece arc x p ^ 2 + 2 * expandedPiece arc x p)
    hn (by dsimp [expandedRootL]; field_simp [hn])
    (by dsimp [expandedRootP]; field_simp [hn])
  have hr := expandedRoot_P_hasDerivAt arc hs x p
  have hl := (expanded_coordinate_jets arc x p).2.2.2
  cases reciprocal
  · convert hr.mul hl using 1
    · rfl
    · exact hc.1
  · convert hl.div hr hn using 1
    · rfl
    · exact hc.2

lemma expandedForms_continuous (reciprocal arc : Bool) {s : ℂ}
    (hs : s ∈ lowerContourDomain) :
    Continuous (fun v : ℝ × ℝ => expandedForm reciprocal arc s v.1 v.2) ∧
      Continuous (fun v : ℝ × ℝ => expandedFormL reciprocal arc s v.1 v.2) := by
  have hR : Continuous (fun v : ℝ × ℝ => expandedRoot arc s v.1 v.2) := by
    cases arc
    · exact expandedLineRoot_continuous hs
    · exact expandedArcRoot_continuous hs
  have hU : Continuous (fun v : ℝ × ℝ => expandedPiece arc v.1 v.2) := by
    cases arc <;> dsimp [expandedPiece, expandedArc, expandedLine, expandedCenter, expandedRadius,
      expandedA, expandedB, contourWeight, lowerArcPhase] <;> fun_prop
  have hP : Continuous (fun v : ℝ × ℝ => expandedPieceP arc v.1 v.2) := by
    cases arc <;> dsimp [expandedPieceP, expandedRadius, expandedA, expandedB, contourWeight,
      lowerArcPhase] <;> fun_prop
  have hL : Continuous (fun v : ℝ × ℝ => expandedPieceL arc v.1 v.2) := by
    cases arc <;> dsimp [expandedPieceL, expandedWeightVelocity, lowerArcPhase] <;> fun_prop
  have hM : Continuous (fun v : ℝ × ℝ => expandedPieceLP arc v.1 v.2) := by
    cases arc <;> dsimp [expandedPieceLP, expandedWeightVelocity, lowerArcPhase] <;> fun_prop
  have hD : Continuous (fun v : ℝ × ℝ => expandedRootL arc s v.1 v.2) :=
    (((hU.pow 2).add (hU.const_mul 2)).mul hL).div (hR.const_mul 2)
      (fun v => mul_ne_zero (by norm_num) (expandedRoot_ne_zero arc hs v.1 v.2))
  cases reciprocal
  · exact ⟨hR.mul hP, (hD.mul hP).add (hR.mul hM)⟩
  · exact ⟨hP.div hR (fun v => expandedRoot_ne_zero arc hs v.1 v.2),
      ((hM.mul hR).sub (hP.mul hD)).div (hR.pow 2)
        (fun v => pow_ne_zero 2 (expandedRoot_ne_zero arc hs v.1 v.2))⟩

lemma expandedPieceL_endpoints (x : ℝ) :
    expandedPieceL false x 1 = expandedPieceL true x 0 ∧
      expandedPieceL true x 1 = expandedPieceL false x 0 := by
  norm_num only [expandedPieceL, Bool.false_eq_true, ite_false, ite_true,
    Complex.ofReal_zero, Complex.ofReal_one, lowerArcPhase_zero, lowerArcPhase_one,
    mul_one, mul_zero, add_zero, mul_neg_one]
  push_cast
  constructor <;> ring

lemma expandedFlux_endpoints (reciprocal : Bool) {s : ℂ}
    (hs : s ∈ lowerContourDomain) (x : ℝ) :
    expandedFlux reciprocal false s x 1 = expandedFlux reciprocal true s x 0 ∧
      expandedFlux reciprocal true s x 1 = expandedFlux reciprocal false s x 0 := by
  have hj := expanded_join hs x
  have hb := expanded_closed hs x
  have he := expandedPieceL_endpoints x
  cases reciprocal <;> constructor
  · change expandedLineRoot s x 1 * _ = expandedArcRoot s x 0 * _
    rw [hj, he.1]
  · change expandedArcRoot s x 1 * _ = expandedLineRoot s x 0 * _
    rw [hb, he.2]
  · change _ / expandedLineRoot s x 1 = _ / expandedArcRoot s x 0
    rw [hj, he.1]
  · change _ / expandedArcRoot s x 1 = _ / expandedLineRoot s x 0
    rw [hb, he.2]

def expandedLowerPeriod (s : ℂ) (x : ℝ) : ℂ :=
  (∫ p : ℝ in (0 : ℝ)..1, expandedForm false false s x p) +
    ∫ p : ℝ in (0 : ℝ)..1, expandedForm false true s x p

def expandedLowerReciprocalPeriod (s : ℂ) (x : ℝ) : ℂ :=
  (∫ p : ℝ in (0 : ℝ)..1, expandedForm true false s x p) +
    ∫ p : ℝ in (0 : ℝ)..1, expandedForm true true s x p

/-- The moving base and intermediate endpoint terms cancel by actual sheet/velocity glue. -/
theorem expanded_forms_integrals_constant (reciprocal : Bool) {s : ℂ}
    (hs : s ∈ lowerContourDomain) (x y : ℝ) :
    ((∫ p : ℝ in (0 : ℝ)..1, expandedForm reciprocal false s x p) +
      ∫ p : ℝ in (0 : ℝ)..1, expandedForm reciprocal true s x p) =
      (∫ p : ℝ in (0 : ℝ)..1, expandedForm reciprocal false s y p) +
        ∫ p : ℝ in (0 : ℝ)..1, expandedForm reciprocal true s y p := by
  have hclosed (z : ℝ) : ∑ arc : Bool,
      (expandedFlux reciprocal arc s z 1 - expandedFlux reciprocal arc s z 0) = 0 := by
    rw [Fintype.sum_bool]
    have hh := expandedFlux_endpoints reciprocal hs z
    rw [hh.1, hh.2]
    ring
  have hh := actualPiecesVariation_constant (F := fun arc => expandedForm reciprocal arc s)
    (G := fun arc => expandedFormL reciprocal arc s) (B := fun arc => expandedFlux reciprocal arc s)
    (fun arc => (expandedForms_continuous reciprocal arc hs).1)
    (fun arc => (expandedForms_continuous reciprocal arc hs).2)
    (fun arc z p => expandedForm_L_hasDerivAt reciprocal arc hs z p)
    (fun arc z p => expandedFlux_P_hasDerivAt reciprocal arc hs z p) hclosed x y
  simpa only [Fintype.sum_bool, add_comm] using hh

lemma expanded_initial_coordinates (p : ℝ) :
    expandedLine 0 p = lowerLineCoordinate (p : ℂ) ∧
      expandedArc 0 p = lowerArcCoordinate (p : ℂ) := by
  constructor
  · dsimp [expandedLine, expandedA, expandedB]
    rw [contourWeight_zero]
    push_cast
    unfold lowerLineCoordinate
    ring
  · norm_num [expandedArc, expandedCenter, expandedRadius, expandedA, expandedB,
      contourWeight_zero, lowerArcCoordinate]

lemma expanded_initial_roots (s : ℂ) (p : ℝ) :
    expandedRoot false s 0 p = lowerLineRoot s (p : ℂ) ∧
      expandedRoot true s 0 p = lowerArcRoot s (p : ℂ) := by
  constructor
  · change -sqrt (nativeCubic (expandedLine 0 p) s) = _
    rw [(expanded_initial_coordinates p).1]
    rfl
  · dsimp [expandedRoot, expandedArcRoot, lowerArcRoot]
    congr 1
    · dsimp [expandedReferenceRoot, lowerArcReferenceRoot]
      rw [(expanded_initial_coordinates p).2]
      congr 2
      dsimp [expandedAuxRoot, lowerArcAuxRoot]
      congr 2
      norm_num [expandedAuxRadicand, expandedCenter, expandedRadius, expandedA, expandedB,
        contourWeight_zero, lowerArcAuxRadicand]
    · rw [expandedRatio, lowerArcRatio, (expanded_initial_coordinates p).2]

lemma expanded_initial_velocities (p : ℝ) :
    expandedPieceP false 0 p = lowerLineVelocity (p : ℂ) ∧
      expandedPieceP true 0 p = lowerArcVelocity (p : ℂ) := by
  norm_num [expandedPieceP, expandedRadius, expandedA, expandedB, contourWeight_zero,
    lowerLineVelocity, lowerArcVelocity]

lemma expanded_initial_periods (s : ℂ) :
    expandedLowerPeriod s 0 = nativeLowerContourPeriod s ∧
      expandedLowerReciprocalPeriod s 0 = nativeLowerContourReciprocalPeriod s := by
  constructor
  · unfold expandedLowerPeriod nativeLowerContourPeriod
    congr 1 <;> apply intervalIntegral.integral_congr <;> intro p _
    · change expandedRoot false s 0 p * expandedPieceP false 0 p = _
      rw [(expanded_initial_roots s p).1, (expanded_initial_velocities p).1]
    · change expandedRoot true s 0 p * expandedPieceP true 0 p = _
      rw [(expanded_initial_roots s p).2, (expanded_initial_velocities p).2]
  · unfold expandedLowerReciprocalPeriod nativeLowerContourReciprocalPeriod
    congr 1 <;> apply intervalIntegral.integral_congr <;> intro p _
    · change expandedPieceP false 0 p / expandedRoot false s 0 p = _
      rw [(expanded_initial_roots s p).1, (expanded_initial_velocities p).1]
    · change expandedPieceP true 0 p / expandedRoot true s 0 p = _
      rw [(expanded_initial_roots s p).2, (expanded_initial_velocities p).2]

/-- Every member is the same actual J, proved by the true expanding-family variation. -/
theorem expandedLowerPeriod_eq {s : ℂ} (hs : s ∈ lowerContourDomain) (x : ℝ) :
    expandedLowerPeriod s x = nativeLowerContourPeriod s :=
  (expanded_forms_integrals_constant false hs x 0).trans (expanded_initial_periods s).1

theorem expandedLowerReciprocalPeriod_eq {s : ℂ} (hs : s ∈ lowerContourDomain) (x : ℝ) :
    expandedLowerReciprocalPeriod s x = nativeLowerContourReciprocalPeriod s :=
  (expanded_forms_integrals_constant true hs x 0).trans (expanded_initial_periods s).2

/-- The terminal actual coordinates are -6 to 6 and the clockwise lower radius-six arc. -/
lemma expanded_terminal_coordinates (p : ℝ) :
    expandedLine 1 p = -6 + 12 * (p : ℂ) ∧
      expandedArc 1 p = 6 * lowerArcPhase (p : ℂ) := by
  constructor
  · dsimp [expandedLine, expandedA, expandedB]
    rw [contourWeight_one]
    push_cast
    ring
  · norm_num [expandedArc, expandedCenter, expandedRadius, expandedA, expandedB, contourWeight_one]

theorem expanded_terminal_J_L {s : ℂ} (hs : s ∈ lowerContourDomain) :
    expandedLowerPeriod s 1 = nativeLowerContourPeriod s ∧
      expandedLowerReciprocalPeriod s 1 = nativeLowerContourReciprocalPeriod s :=
  ⟨expandedLowerPeriod_eq hs 1, expandedLowerReciprocalPeriod_eq hs 1⟩

/-- The same X=u, Y=sqrt(3)*r normalization gives an actual regular curve point. -/
theorem expandedPiece_regular (arc : Bool) {s : ℂ} (hs : s ∈ lowerContourDomain) (x p : ℝ) :
    (nativeWeierstrass s).toAffine.Nonsingular (expandedPiece arc x p)
      (((Real.sqrt 3 : ℝ) : ℂ) * expandedRoot arc s x p) :=
  lowerContour_regular_point _ _ _ (expandedRoot_square arc s x p)
    (expandedRoot_ne_zero arc hs x p)

end WP.Analysis.PainleveNativeExpandedLower
