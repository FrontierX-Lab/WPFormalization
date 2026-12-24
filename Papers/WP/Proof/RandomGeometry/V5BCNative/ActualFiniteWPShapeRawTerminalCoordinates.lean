import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeTerminalNondegeneracy
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeOpenRatios

/-! The original finite shape has a square carrier of raw positive terminal data.
These coordinates reconstruct all its original marked words locally using the
nondegenerate, physically ordered origin-period relation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups ContDiff Topology
open Matrix Set Filter
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding

/-- The independent original positive terminal folds, each in pole and log-scale coordinates. -/
abbrev ActualFiniteWPRawTerminalCoordinates (s : Shape) := ActualFiniteWPFreeTerminal s → ℝ × ℝ

noncomputable instance actualFiniteWPFreeTerminalFintype (s : Shape) :
    Fintype (ActualFiniteWPFreeTerminal s) := Fintype.ofFinite _

/-- Read the original free positive terminal data from genuine log-ratio shape coordinates. -/
def actualFiniteWPRawTerminalReadout (s : Shape) (z : Coordinates s) :
    ActualFiniteWPRawTerminalCoordinates s :=
  fun i => actualFiniteWPTerminalCoordinates
    (actualFiniteShapeRelativeWordSL s z (FreeGroup.of (.inr i.val)))

private def actualFiniteWPRawTerminal (s : Shape) (u : ActualFiniteWPRawTerminalCoordinates s)
    (i : LeafNodeIndex s) : SL(2, ℝ) := by
  classical
  exact if hi : i = actualFiniteShapeRightmostTerminal s then 1
    else actualFiniteWPTerminalMatrix (u ⟨i,hi⟩)

/-- Evaluate the actual ordered prefix using the independent positive terminal data. -/
def actualFiniteWPRawTerminalPrefix (s : Shape) (u : ActualFiniteWPRawTerminalCoordinates s) :
    SL(2, ℝ) :=
  ((actualFiniteShapeTerminalPrefixOrder s).map (actualFiniteWPRawTerminal s u)).prod

/-- The ambient word homomorphism reconstructed in the original root gauge and SL sign. -/
def actualFiniteWPRawTerminalRepresentation (s : Shape) (positive : Bool)
    (u : ActualFiniteWPRawTerminalCoordinates s) : FreeGroup (LeafIndex s) →* SL(2, ℝ) := by
  classical
  exact FreeGroup.lift fun j => match j with
    | .inl _ => leafTranslationSL
    | .inr i => if i = actualFiniteShapeRightmostTerminal s then
        actualFiniteWPRecoverLastTerminal (actualFiniteWPRawTerminalPrefix s u) positive
      else actualFiniteWPRawTerminal s u i

/-- The literal SL period sign varies continuously through its real trace. -/
def actualFiniteWPTerminalPeriodTrace (s : Shape) (z : Coordinates s) : ℝ :=
  Matrix.trace (actualFiniteShapeRelativeWordSL s z
    (actualFiniteShapeTerminalWord s * FreeGroup.of (.inl ()))).val

theorem continuous_actual_finite_wp_terminal_period_trace (s : Shape) :
    Continuous (actualFiniteWPTerminalPeriodTrace s) := by
  let W := actualFiniteShapeTerminalWord s * FreeGroup.of (.inl ())
  change Continuous (fun z => Matrix.trace (actualFiniteShapeRelativeWordSL s z W).val)
  simp only [Matrix.trace_fin_two]
  exact ((contDiff_actual_finite_shape_relative_word_entry s W 0 0).continuous).add
    ((contDiff_actual_finite_shape_relative_word_entry s W 1 1).continuous)

/-- The original signed period branch is locally constant wherever the trace
has its actual value. -/
theorem actual_finite_wp_terminal_period_sign_eventually (s : Shape) (z : Coordinates s)
    (p : Bool) (hTrace : actualFiniteWPTerminalPeriodTrace s z = if p then 2 else -2) :
    ∀ᶠ v in 𝓝 z, 0 < actualFiniteWPTerminalPeriodTrace s v ↔ p = true := by
  have hCont : ContinuousAt (actualFiniteWPTerminalPeriodTrace s) z :=
    (continuous_actual_finite_wp_terminal_period_trace s).continuousAt
  cases p
  · have hn : actualFiniteWPTerminalPeriodTrace s z < 0 := by rw [hTrace]; norm_num
    filter_upwards [hCont.eventually_lt continuousAt_const hn] with v hv
    exact iff_of_false (not_lt_of_ge hv.le) Bool.false_ne_true
  · have hp : 0 < actualFiniteWPTerminalPeriodTrace s z := by rw [hTrace]; norm_num
    filter_upwards [continuousAt_const.eventually_lt hCont hp] with v hv
    exact iff_of_true hv rfl

theorem actual_finite_wp_terminal_period_trace_eq {s : Shape} (z : Coordinates s)
    (positive : Bool) (t : ℝ)
    (hWord : actualFiniteShapeRelativeWordSL s z (actualFiniteShapePrefixWord s) *
      (if positive then actualFiniteShapeRelativeWordSL s z
        (FreeGroup.of (.inr (actualFiniteShapeRightmostTerminal s))) else
        -actualFiniteShapeRelativeWordSL s z
          (FreeGroup.of (.inr (actualFiniteShapeRightmostTerminal s)))) * leafTranslationSL =
            actualFiniteWPLowerUnipotent t) :
    actualFiniteWPTerminalPeriodTrace s z = if positive then 2 else -2 := by
  have hTrace : Matrix.trace (actualFiniteWPLowerUnipotent t).val = 2 := by
    norm_num [actualFiniteWPLowerUnipotent,Matrix.trace_fin_two]
  have hT : actualFiniteWPTerminalPeriodTrace s z = Matrix.trace
      (actualFiniteShapeRelativeWordSL s z (actualFiniteShapePrefixWord s) *
        actualFiniteShapeRelativeWordSL s z
          (FreeGroup.of (.inr (actualFiniteShapeRightmostTerminal s))) *
          leafTranslationSL).val := by
    rw [actualFiniteWPTerminalPeriodTrace,actual_finite_shape_terminal_word_eq_prefix]
    simp only [show ∀ w₁ w₂ : FreeGroup (LeafIndex s),
      actualFiniteShapeRelativeWordSL s z (w₁*w₂) =
        actualFiniteShapeRelativeWordSL s z w₁ * actualFiniteShapeRelativeWordSL s z w₂
      from fun _ _ => (FreeGroup.lift _).map_mul _ _,actual_finite_shape_relative_root_sl]
  rw [hT]
  cases positive
  · simp only [Bool.false_eq_true,ite_false,mul_neg,neg_mul] at hWord
    have h := congrArg (fun M : SL(2, ℝ) => Matrix.trace M.val) hWord
    simp only [Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg,hTrace] at h
    simpa only [Bool.false_eq_true,ite_false,neg_neg] using congrArg Neg.neg h
  · simp only [ite_true] at hWord ⊢
    rw [hWord,hTrace]

/-- At physical strict coordinates, every independent actual terminal matrix is
recovered exactly in the original gauge. -/
theorem actual_finite_wp_raw_terminal_exact {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (i : ActualFiniteWPFreeTerminal s) :
    let z := bcFiniteForestLogLambdaRatios s x
    actualFiniteWPTerminalMatrix (actualFiniteWPRawTerminalReadout s z i) =
      actualFiniteShapeRelativeWordSL s z (FreeGroup.of (.inr i.val)) := by
  intro z
  exact actual_finite_wp_terminal_matrix_coordinates _
    (actual_finite_shape_positive_terminal_trace s z _)
    (actual_finite_shape_terminal_lower_entry_neg x hx R i.val)

/-- At a true shape, no additional constraint is introduced by the prefix: it
is the exact original ordered product of the recovered independent matrices. -/
theorem actual_finite_wp_raw_terminal_prefix_exact {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) :
    let z := bcFiniteForestLogLambdaRatios s x
    actualFiniteWPRawTerminalPrefix s (actualFiniteWPRawTerminalReadout s z) =
      actualFiniteShapeRelativeWordSL s z (actualFiniteShapePrefixWord s) := by
  intro z
  classical
  simp only [actualFiniteWPRawTerminalPrefix,actualFiniteShapePrefixWord,
    actualFiniteShapeRelativeWordSL,map_list_prod,List.map_map,Function.comp_def,
    FreeGroup.lift_apply_of]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hLast : j ≠ actualFiniteShapeRightmostTerminal s := by
    rintro rfl
    exact actual_finite_shape_rightmost_not_in_prefix s hj
  simp only [actualFiniteWPRawTerminal,dite_eq_right hLast]
  have h := actual_finite_wp_raw_terminal_exact x hx R ⟨j,hLast⟩
  simpa only [actualFiniteShapeRelativeWordSL,FreeGroup.lift_apply_of] using h

/-- The signed raw terminal reconstruction is the original word homomorphism
on the exact strict data. The sign is read from the original period trace. -/
theorem actual_finite_wp_raw_terminal_representation_exact {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (positive : Bool) (hTrace : 0 < actualFiniteWPTerminalPeriodTrace s
      (bcFiniteForestLogLambdaRatios s x) ↔ positive = true) :
    let z := bcFiniteForestLogLambdaRatios s x
    ∀ w, actualFiniteWPRawTerminalRepresentation s positive
      (actualFiniteWPRawTerminalReadout s z) w = actualFiniteShapeRelativeWordSL s z w := by
  intro z w
  classical
  obtain ⟨p,hWord⟩ := actual_finite_shape_original_terminal_relation x hx R.val
  have hTr := actual_finite_wp_terminal_period_trace_eq z p _ hWord
  have hp : p = positive := by
    rw [hTr] at hTrace
    cases p <;> cases positive <;> simp_all
    linarith
  subst p
  suffices he : ∀ j, actualFiniteWPRawTerminalRepresentation s positive
      (actualFiniteWPRawTerminalReadout s z) (FreeGroup.of j) =
        actualFiniteShapeRelativeWordSL s z (FreeGroup.of j) by
    exact DFunLike.congr_fun (FreeGroup.ext_hom _ _ he) w
  intro j
  rw [actualFiniteWPRawTerminalRepresentation,FreeGroup.lift_apply_of]
  rcases j with _ | i
  · exact (actual_finite_shape_relative_root_sl s z).symm
  · by_cases hLast : i = actualFiniteShapeRightmostTerminal s
    · subst i
      have hP := actual_finite_wp_raw_terminal_prefix_exact x hx R
      change actualFiniteWPRawTerminalPrefix s (actualFiniteWPRawTerminalReadout s z) = _ at hP
      simp only [ite_true,hP]
      apply actual_finite_wp_recover_last_terminal_eq _ _ _ _
        (actual_finite_shape_terminal_trace_slope_ne_zero x hx R)
        (actual_finite_shape_positive_terminal_trace s z _) hWord
    · simp only [ite_eq_right hLast,actualFiniteWPRawTerminal,dite_eq_right hLast]
      exact actual_finite_wp_raw_terminal_exact x hx R ⟨i,hLast⟩

/-- The actual independent raw terminal readout is C¹ at every strict finite parameter. -/
theorem contDiffAt_actual_finite_wp_raw_terminal_readout {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) :
    ContDiffAt ℝ 1 (actualFiniteWPRawTerminalReadout s) (bcFiniteForestLogLambdaRatios s x) := by
  apply contDiffAt_pi.mpr
  intro i
  let C (z : Coordinates s) := actualFiniteShapeRelativeWordSL s z (FreeGroup.of (.inr i.val))
  let z := bcFiniteForestLogLambdaRatios s x
  have hc (a b : Fin 2) : ContDiffAt ℝ 1 (fun p => C p a b) z :=
    (contDiff_actual_finite_shape_relative_word_entry s _ a b).contDiffAt
  have h0 : C z 1 0 < 0 := actual_finite_shape_terminal_lower_entry_neg x hx R i.val
  exact (((hc 0 0).sub contDiffAt_const).div (hc 1 0) h0.ne).prodMk
    ((hc 1 0).neg.log (neg_pos.mpr h0).ne')

private theorem raw_matrix_mul_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {A B : E → SL(2, ℝ)}
    (hA : ∀ i j, ContDiffAt ℝ 1 (fun z => A z i j) u)
    (hB : ∀ i j, ContDiffAt ℝ 1 (fun z => B z i j) u) (i j : Fin 2) :
    ContDiffAt ℝ 1 (fun z => (A z * B z) i j) u := by
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  exact ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))

private theorem raw_matrix_inv_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {A : E → SL(2, ℝ)}
    (hA : ∀ i j, ContDiffAt ℝ 1 (fun z => A z i j) u) (i j : Fin 2) :
    ContDiffAt ℝ 1 (fun z => (A z)⁻¹ i j) u := by
  simp only [Matrix.SpecialLinearGroup.SL2_inv_expl]
  fin_cases i <;> fin_cases j
  · exact hA 1 1
  · exact (hA 0 1).neg
  · exact (hA 1 0).neg
  · exact hA 0 0

private theorem raw_matrix_trace_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E} {A : E → SL(2, ℝ)}
    (hA : ∀ i j, ContDiffAt ℝ 1 (fun z => A z i j) u) :
    ContDiffAt ℝ 1 (fun z => Matrix.trace (A z).val) u := by
  simp only [Matrix.trace_fin_two]
  exact (hA 0 0).add (hA 1 1)

private theorem raw_terminal_contDiffAt (s : Shape) (u : ActualFiniteWPRawTerminalCoordinates s)
    (k : LeafNodeIndex s) (i j : Fin 2) :
    ContDiffAt ℝ 1 (fun z => actualFiniteWPRawTerminal s z k i j) u := by
  classical
  by_cases hk : k = actualFiniteShapeRightmostTerminal s
  · simp only [actualFiniteWPRawTerminal,dite_eq_left hk]
    exact contDiffAt_const
  · simp only [actualFiniteWPRawTerminal,dite_eq_right hk]
    have h : ContDiffAt ℝ 1 (fun z : ActualFiniteWPRawTerminalCoordinates s => z ⟨k,hk⟩) u :=
      (contDiff_apply ℝ (E := ℝ × ℝ) (⟨k,hk⟩ : ActualFiniteWPFreeTerminal s)).contDiffAt
    exact ((contDiff_actual_finite_wp_terminal_matrix i j).of_le (by simp)).contDiffAt.comp u h

private theorem raw_prefix_contDiffAt (s : Shape) (u : ActualFiniteWPRawTerminalCoordinates s)
    (i j : Fin 2) : ContDiffAt ℝ 1 (fun z => actualFiniteWPRawTerminalPrefix s z i j) u := by
  unfold actualFiniteWPRawTerminalPrefix
  induction actualFiniteShapeTerminalPrefixOrder s generalizing i j with
  | nil => exact contDiffAt_const
  | cons k ks ih =>
    simp only [List.map_cons,List.prod_cons]
    exact raw_matrix_mul_contDiffAt (raw_terminal_contDiffAt s u k) ih i j

private theorem raw_last_matrix_contDiffAt (s : Shape) (u : ActualFiniteWPRawTerminalCoordinates s)
    (f : ActualFiniteWPRawTerminalCoordinates s → ℝ) (hf : ContDiffAt ℝ 1 f u) (i j : Fin 2) :
    ContDiffAt ℝ 1 (fun z => actualFiniteWPLastTerminalMatrix
      (actualFiniteWPRawTerminalPrefix s z) (f z) i j) u := by
  unfold actualFiniteWPLastTerminalMatrix
  have hL (a b : Fin 2) : ContDiffAt ℝ 1 (fun z => actualFiniteWPLowerUnipotent (f z) a b) u := by
    fin_cases a <;> fin_cases b
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact hf
    · exact contDiffAt_const
  apply raw_matrix_mul_contDiffAt _ (fun _ _ => contDiffAt_const)
  exact raw_matrix_mul_contDiffAt (raw_matrix_inv_contDiffAt (raw_prefix_contDiffAt s u)) hL

private theorem raw_recovered_last_contDiffAt (s : Shape)
    (u : ActualFiniteWPRawTerminalCoordinates s) (positive : Bool)
    (hSlope : actualFiniteWPLastTerminalTraceSlope (actualFiniteWPRawTerminalPrefix s u) ≠ 0)
    (i j : Fin 2) : ContDiffAt ℝ 1 (fun z => actualFiniteWPRecoverLastTerminal
      (actualFiniteWPRawTerminalPrefix s z) positive i j) u := by
  let P := actualFiniteWPRawTerminalPrefix s
  let T₁ (z : ActualFiniteWPRawTerminalCoordinates s) := Matrix.trace
    (actualFiniteWPLastTerminalMatrix (P z) 1).val
  let T₀ (z : ActualFiniteWPRawTerminalCoordinates s) := Matrix.trace
    (actualFiniteWPLastTerminalMatrix (P z) 0).val
  have h₁ : ContDiffAt ℝ 1 T₁ u := raw_matrix_trace_contDiffAt
    (raw_last_matrix_contDiffAt s u (fun _ => 1) contDiffAt_const)
  have h₀ : ContDiffAt ℝ 1 T₀ u := raw_matrix_trace_contDiffAt
    (raw_last_matrix_contDiffAt s u (fun _ => 0) contDiffAt_const)
  let f (z : ActualFiniteWPRawTerminalCoordinates s) :=
    ((if positive then 2 else -2) - T₀ z) / (T₁ z - T₀ z)
  have hf : ContDiffAt ℝ 1 f u := (contDiffAt_const.sub h₀).div (h₁.sub h₀) hSlope
  have h := raw_last_matrix_contDiffAt s u f hf i j
  cases positive
  · simpa only [actualFiniteWPRecoverLastTerminal,Bool.false_eq_true,ite_false,
      Matrix.SpecialLinearGroup.coe_neg,Matrix.neg_apply,f,T₀,T₁,P,
      actualFiniteWPLastTerminalTraceSlope]
      using h.neg
  · exact h

/-- All reconstructed marked-word entries are C¹ where the exact period solves
for the last fold. -/
theorem contDiffAt_actual_finite_wp_raw_representation_word (s : Shape)
    (u : ActualFiniteWPRawTerminalCoordinates s) (positive : Bool)
    (hSlope : actualFiniteWPLastTerminalTraceSlope (actualFiniteWPRawTerminalPrefix s u) ≠ 0)
    (w : FreeGroup (LeafIndex s)) (i j : Fin 2) :
    ContDiffAt ℝ 1 (fun z => actualFiniteWPRawTerminalRepresentation s positive z w i j) u := by
  classical
  have hg (k : LeafIndex s) (a b : Fin 2) : ContDiffAt ℝ 1
      (fun z => actualFiniteWPRawTerminalRepresentation s positive z (FreeGroup.of k) a b) u := by
    cases k with
    | inl k => simp only [actualFiniteWPRawTerminalRepresentation,FreeGroup.lift_apply_of]
               exact contDiffAt_const
    | inr k =>
      by_cases hk : k = actualFiniteShapeRightmostTerminal s
      · simp only [actualFiniteWPRawTerminalRepresentation,FreeGroup.lift_apply_of,ite_eq_left hk]
        exact raw_recovered_last_contDiffAt s u positive hSlope a b
      · simp only [actualFiniteWPRawTerminalRepresentation,FreeGroup.lift_apply_of,ite_eq_right hk]
        exact raw_terminal_contDiffAt s u k a b
  induction w using FreeGroup.induction_on generalizing i j with
  | one => simp only [map_one]; exact contDiffAt_const
  | of k => exact hg k i j
  | inv_of k _ => simp only [map_inv]; exact raw_matrix_inv_contDiffAt (hg k) i j
  | mul a b ha hb => simp only [map_mul]; exact raw_matrix_mul_contDiffAt ha hb i j

/-- The original word reconstruction also applies to deformed marked representations
in the same root gauge, using their literal signed period. -/
theorem actual_finite_wp_raw_terminal_rigidity (s : Shape)
    (u : ActualFiniteWPRawTerminalCoordinates s) (p : Bool) (t : ℝ)
    (rho : FreeGroup (LeafIndex s) →* SL(2, ℝ))
    (hRoot : rho (FreeGroup.of (.inl ())) = leafTranslationSL)
    (hIndependent : ∀ i : ActualFiniteWPFreeTerminal s,
      rho (FreeGroup.of (.inr i.val)) = actualFiniteWPTerminalMatrix (u i))
    (hTrace : Matrix.trace
      (rho (FreeGroup.of (.inr (actualFiniteShapeRightmostTerminal s)))).val = 2)
    (hSlope : actualFiniteWPLastTerminalTraceSlope (actualFiniteWPRawTerminalPrefix s u) ≠ 0)
    (hPeriod : rho (actualFiniteShapePrefixWord s) *
      (if p then rho (FreeGroup.of (.inr (actualFiniteShapeRightmostTerminal s))) else
        -rho (FreeGroup.of (.inr (actualFiniteShapeRightmostTerminal s)))) * leafTranslationSL =
          actualFiniteWPLowerUnipotent t) :
    actualFiniteWPRawTerminalRepresentation s p u = rho := by
  classical
  have hP : actualFiniteWPRawTerminalPrefix s u = rho (actualFiniteShapePrefixWord s) := by
    simp only [actualFiniteWPRawTerminalPrefix,actualFiniteShapePrefixWord,map_list_prod,
      List.map_map,Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hLast : i ≠ actualFiniteShapeRightmostTerminal s :=
      fun h => actual_finite_shape_rightmost_not_in_prefix s (h ▸ hi)
    simp only [actualFiniteWPRawTerminal,dite_eq_right hLast]
    exact (hIndependent ⟨i,hLast⟩).symm
  apply FreeGroup.ext_hom
  intro a
  simp only [actualFiniteWPRawTerminalRepresentation,FreeGroup.lift_apply_of]
  rcases a with _ | i
  · exact hRoot.symm
  · by_cases hLast : i = actualFiniteShapeRightmostTerminal s
    · subst i
      simp only [ite_true]
      rw [←hP] at hPeriod
      exact actual_finite_wp_recover_last_terminal_eq _ _ _ _ hSlope hTrace hPeriod
    · simp only [ite_eq_right hLast,actualFiniteWPRawTerminal,dite_eq_right hLast]
      exact (hIndependent ⟨i,hLast⟩).symm

end WP.V5.Brownian.BC.FiniteForestGeometry
