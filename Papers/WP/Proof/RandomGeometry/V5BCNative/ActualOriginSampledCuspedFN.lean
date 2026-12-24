import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginCenteredCuspedFN
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFullCuffDeck
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginReferenceTraceProfiles

/-! The genuine ordinary marked FN chart is read from finitely many
original marked axial words via whole-cuff physical trace samples. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.Statements WP.V5.Local.BorderedSource
open WP.V5.BoundaryRelabelProposal

namespace WP.V5.Brownian.BC

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g}

private def actual_cusped_bordered_rep (ρ : MarkedRepresentation P) :
    BorderedWP.MarkedRepresentation P (fun _ => 0) :=
  ⟨ρ.val,(BorderedWP.actual_zero_mixedAdmissible_iff P ρ.val).mpr ρ.property⟩

private theorem actual_marked_physical_twist_zero (C : ClassicalFNCoordinates D)
    (i : Fin (pantsDimension g n)) (x : MarkedClass P) : actualMarkedPhysicalTwist C i x 0 = x := by
  unfold actualMarkedPhysicalTwist
  conv_rhs => rw [←C.chart.symm_apply_apply x]
  congr 1
  apply Subtype.ext
  refine Prod.ext rfl (funext fun j => ?_)
  change (C.chart x).val.2 j + (if j = i then (0 : ℝ) else 0) = (C.chart x).val.2 j
  rw [ite_self,add_zero]

private theorem actual_origin_positive_profile_strict_centres (a b c r : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hTrace : ∀ t : ℝ, 2 < a*Real.exp (r*t)+b*Real.exp (-(r*t))+c) :
    let f (t : ℝ) := 2*Real.arcosh ((a*Real.exp (r*t)+b*Real.exp (-(r*t))+c)/2)
    ∃ q, StrictAntiOn f (Iic q) ∧ StrictMonoOn f (Ici q) := by
  intro f
  let T (t : ℝ) := a*Real.exp t+b*Real.exp (-t)+c
  have hT (t : ℝ) : 2 < T t := by
    have ht := hTrace (t/r)
    have he : r*(t/r) = t := by field_simp
    rwa [he] at ht
  obtain ⟨q,hL,hR⟩ := abs_trace_two_exponentials_has_strict_centre a b c ha.ne' hb.ne'
    (fun t => (show 0 < T t by linarith only [hT t]).ne')
  have hComp (u v : ℝ) (h : |T (r*u)| < |T (r*v)|) : f u < f v := by
    rw [abs_of_pos (by linarith only [hT (r*u)]),abs_of_pos (by linarith only [hT (r*v)])] at h
    apply mul_lt_mul_of_pos_left _ (by norm_num)
    exact (Real.arcosh_lt_arcosh (by linarith only [hT (r*u)])
      (by linarith only [hT (r*v)])).mpr (by linarith only [h])
  refine ⟨q/r,?_,?_⟩
  · intro u hu v hv huv
    have hU := (le_div_iff₀ hr).mp hu
    have hV := (le_div_iff₀ hr).mp hv
    apply hComp
    exact hL (show r*u ≤ q by rwa [mul_comm]) (show r*v ≤ q by rwa [mul_comm])
      (mul_lt_mul_of_pos_left huv hr)
  · intro u hu v hv huv
    have hU := (div_le_iff₀ hr).mp hu
    have hV := (div_le_iff₀ hr).mp hv
    apply hComp
    exact hR (show q ≤ r*u by rwa [mul_comm]) (show q ≤ r*v by rwa [mul_comm])
      (mul_lt_mul_of_pos_left huv hr)

set_option maxHeartbeats 1800000 in
-- The proof compares physical twist representatives, fixed deck words and the original centered chart.
/-- For the original reference pants, a genuine ordinary FN chart and its
original marked measure admit the exact two-coefficient sampled trace readout. -/
theorem actual_marked_cusp_fn_chart_from_axial_word_samples (C : ClassicalFNCoordinates D) :
    let I := Fin (pantsDimension g n)
    ∃ (F : ClassicalFNCoordinates D) (r : I → ℝ) (W : I → Fin 4 → Deck R.val),
      markedFNMeasure F = markedFNMeasure C ∧ (∀ j, 0 < r j) ∧
      (∀ (ρ : MarkedRepresentation P) j l, IsAxial (ρ.val.hom (W j l))) ∧
      ∀ (ρ : MarkedRepresentation P),
        let L j := physicalLength (ρ.val.hom (W j 0))
        let T (j : I) (l : Fin 4) := 2 * Real.cosh (physicalLength (ρ.val.hom (W j l))/2)
        let A (j : I) := actualOriginTraceCoefficientSamples (L j) (r j) (T j 1) (T j 2) (T j 3)
        (∀ j, 0 < L j ∧ 0 < (A j).1 ∧ 0 < (A j).2) ∧
        (F.chart (toMarkedClass ρ)).val = (L,fun j => -(Real.log ((A j).2/(A j).1)/(2*r j))) := by
  classical
  intro I
  let X := actualOriginReferenceTraceProfiles D
  have hActive (i : I) {L : Fin n → ℝ}
      (ρ : BorderedWP.MarkedRepresentation P L) (σ : ℝ → BorderedWP.MarkedRepresentation P L)
      (hTw : ∀ t, BorderedWP.PhysicalTwistRelation D i ρ (σ t) t) :
      ∃ c : ℝ, StrictAntiOn (fun t => physicalLength ((σ t).val.hom (X.tracer i))) (Iic c) ∧
        StrictMonoOn (fun t => physicalLength ((σ t).val.hom (X.tracer i))) (Ici c) := by
    obtain ⟨a,b,c,ha,hb,hP⟩ := X.profile i ρ σ hTw
    have h := actual_origin_positive_profile_strict_centres a b c (X.rate i) ha hb (X.rate_pos i)
      (fun t => (hP t).1)
    let E (t : ℝ) := a*Real.exp (X.rate i*t)+b*Real.exp (-(X.rate i*t))+c
    have hh : (fun t => physicalLength ((σ t).val.hom (X.tracer i))) =
      (fun t => 2*Real.arcosh (E t/2)) := funext fun t => (hP t).2
    rw [hh]
    exact h
  obtain ⟨q,hq,hCov,hCent⟩ := actual_marked_cusp_twist_centres_from_fixed_words C X.tracer
    X.spectator hActive X.axial
  obtain ⟨F,hMeasure,hF⟩ := actual_marked_cusp_fn_chart_with_covariant_centres C q hq hCov
  obtain ⟨H,hH⟩ := actual_origin_reference_full_cuff_deck_homs D
  let W (i : I) : Fin 4 → Deck R.val := ![(D.axis i).deck,H i false (X.tracer i),X.tracer i,H i true (X.tracer i)]
  have hRead (ρ : MarkedRepresentation P) (i : I) :
      let L := physicalLength (ρ.val.hom (D.axis i).deck)
      let T (l : Fin 4) := 2 * Real.cosh (physicalLength (ρ.val.hom (W i l))/2)
      let A := actualOriginTraceCoefficientSamples L (X.rate i) (T 1) (T 2) (T 3)
      (∀ l, IsAxial (ρ.val.hom (W i l))) ∧ 0 < L ∧ 0 < A.1 ∧ 0 < A.2 ∧
        q i (toMarkedClass ρ) = Real.log (A.2/A.1)/(2*X.rate i) := by
    intro L T A
    choose σ hσ using fun t : ℝ => (C.physicalTwists ρ i t).exists
    obtain ⟨a,b,c,ha,hb,hProfile⟩ := X.profile i (actual_cusped_bordered_rep ρ)
      (fun t => actual_cusped_bordered_rep (σ t)) hσ
    let E (t : ℝ) := a*Real.exp (X.rate i*t)+b*Real.exp (-(X.rate i*t))+c
    have hEval (t : ℝ) : 2 * Real.cosh (physicalLength ((σ t).val.hom (X.tracer i))/2) = E t := by
      have he : physicalLength ((σ t).val.hom (X.tracer i)) = 2*Real.arcosh (E t/2) := (hProfile t).2
      rw [he,show ∀ x : ℝ, 2*x/2=x by intro x; ring,
        Real.cosh_arcosh (by linarith only [(hProfile t).1])]
      change 2*(E t/2) = E t
      ring
    have hLen₀ : physicalLength ((σ 0).val.hom (X.tracer i)) = physicalLength (ρ.val.hom (X.tracer i)) := by
      rw [←actual_marked_cusp_word_length_rep,←actual_marked_cusp_word_length_rep,
        ←actual_marked_physical_twist_eq_of_relation C i ρ (σ 0) 0 (hσ 0),
        actual_marked_physical_twist_zero]
    have hPlus : (σ L).val.hom (X.tracer i) = ρ.val.hom (W i 3) := by
      have h := hH i true ρ (σ L) (hσ L)
      exact congrArg (fun f : Deck R.val →* PSL2 => f (X.tracer i)) h
    have hMinus : (σ (-L)).val.hom (X.tracer i) = ρ.val.hom (W i 1) := by
      have h := hH i false ρ (σ (-L)) (hσ (-L))
      exact congrArg (fun f : Deck R.val →* PSL2 => f (X.tracer i)) h
    have hM : T 1 = E (-L) := by change 2 * Real.cosh (physicalLength (ρ.val.hom (W i 1))/2) = _; rw [←hMinus,hEval]
    have hZ : T 2 = E 0 := by change 2 * Real.cosh (physicalLength (ρ.val.hom (X.tracer i))/2) = _; rw [←hLen₀,hEval]
    have hP : T 3 = E L := by change 2 * Real.cosh (physicalLength (ρ.val.hom (W i 3))/2) = _; rw [←hPlus,hEval]
    have hL : 0 < L := by
      change 0 < physicalLength (ρ.val.hom (D.axis i).deck)
      rw [←C.actualLength ρ i]
      exact (C.chart (toMarkedClass ρ)).property i
    have hA : A = (a,b) := by
      change actualOriginTraceCoefficientSamples L (X.rate i) (T 1) (T 2) (T 3) = _
      rw [hM,hZ,hP]
      exact actual_origin_trace_coefficients_eq_samples L (X.rate i) a b c hL (X.rate_pos i)
    have hAx (l : Fin 4) : IsAxial (ρ.val.hom (W i l)) := by
      fin_cases l
      · let l := WP.V5.Stage1.CoherentLift.classicalLift (Deck R.val) R.val.property.2
        let _ := WP.V5.Stage1.CoherentLift.classicalLift_discrete (Deck R.val) R.val.property.2
        let _ := WP.V5.Stage1.CoherentLift.classicalLift_free (Deck R.val) R.val.property.2
        exact marked_reference_axis_is_axial (actual_cusped_bordered_rep ρ) l (D.axis i)
      · change IsAxial (ρ.val.hom (W i 1))
        rw [←hMinus]
        exact X.axial i (actual_cusped_bordered_rep (σ (-L)))
      · exact X.axial i (actual_cusped_bordered_rep ρ)
      · change IsAxial (ρ.val.hom (W i 3))
        rw [←hPlus]
        exact X.axial i (actual_cusped_bordered_rep (σ L))
    refine ⟨hAx,hL,hA.symm ▸ ha,hA.symm ▸ hb,?_⟩
    let f (t : ℝ) := actualMarkedCuspWordLength (X.tracer i)
      (actualMarkedPhysicalTwist C i (toMarkedClass ρ) t)
    have hfEval (t : ℝ) : f t = 2 * Real.arcosh (E t/2) := by
      unfold f
      rw [actual_marked_physical_twist_eq_of_relation C i ρ (σ t) t (hσ t),
        actual_marked_cusp_word_length_rep]
      exact (hProfile t).2
    let z := Real.log (A.2/A.1)/(2*X.rate i)
    have hz (t : ℝ) (ht : t ≠ z) : E z < E t := by
      dsimp only [z] at ht ⊢
      rw [hA] at ht ⊢
      exact actual_origin_trace_centre_readout a b c (X.rate i) ha hb (X.rate_pos i) t ht
    obtain ⟨hL',hR'⟩ := hCent i (toMarkedClass ρ)
    have hUnique := is_unique_minimum_of_strict_twist_centre hL' hR'
    have hMin (t : ℝ) : f (q i (toMarkedClass ρ)) ≤ f t := by
      rcases le_or_gt t (q i (toMarkedClass ρ)) with h | h
      · exact hL'.antitoneOn h (mem_Iic.mpr le_rfl) h
      · exact hR'.monotoneOn (mem_Ici.mpr le_rfl) h.le h.le
    apply hUnique.unique hMin
    intro t
    change f z ≤ f t
    by_cases ht : t = z
    · rw [ht]
    · rw [hfEval,hfEval]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact ((Real.arcosh_lt_arcosh (by linarith only [(hProfile z).1])
        (by linarith only [(hProfile t).1])).mpr (by linarith only [hz t ht])).le
  refine ⟨F,X.rate,W,hMeasure,X.rate_pos,fun ρ i l => (hRead ρ i).1 l,?_⟩
  intro ρ
  refine ⟨fun j => ⟨(hRead ρ j).2.1,(hRead ρ j).2.2.1,(hRead ρ j).2.2.2.1⟩,?_⟩
  rw [hF]
  refine Prod.ext (funext fun j => C.actualLength ρ j) (funext fun j => ?_)
  exact congrArg Neg.neg (hRead ρ j).2.2.2.2

end WP.V5.Brownian.BC
