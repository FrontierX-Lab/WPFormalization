import Papers.WP.Proof.Local.ConformalWitness.IntersectionCandidate.C0Crossing
import Papers.WP.Proof.Topology.PlanarJordanBridge
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-! Two concrete separating circles for the four-punctured sphere model:
three marked points at `-1,0,1` and the remaining end at infinity. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open Set

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local.ConformalWitness.IntersectionCandidate

def leftFourPunctureCircle : Set ℂ :=
  {z | (z.re+1/2)^2+z.im^2=9/16}

def rightFourPunctureCircle : Set ℂ :=
  {z | (z.re-1/2)^2+z.im^2=9/16}

def leftFourPunctureInside : Set ℂ :=
  {z | (z.re+1/2)^2+z.im^2<9/16}

def rightFourPunctureInside : Set ℂ :=
  {z | (z.re-1/2)^2+z.im^2<9/16}

private def crossingCoordinates (z : ℂ) : ℝ × ℝ :=
  ((z.re-1/2)^2+z.im^2-9/16,(z.re+1/2)^2+z.im^2-9/16)

private def restoreReal (p : ℝ × ℝ) : ℝ := (p.2-p.1)/2

private def restoreImagSq (p : ℝ × ℝ) : ℝ := p.1+9/16-(restoreReal p-1/2)^2

private def restoreCrossingPoint (σ : ℝ) (p : ℝ × ℝ) : ℂ :=
  ⟨restoreReal p, σ*Real.sqrt (restoreImagSq p)⟩

private theorem restoreReal_crossingCoordinates (z : ℂ) :
    restoreReal (crossingCoordinates z) = z.re := by
  unfold restoreReal crossingCoordinates
  ring

private theorem restoreImagSq_crossingCoordinates (z : ℂ) :
    restoreImagSq (crossingCoordinates z) = z.im^2 := by
  unfold restoreImagSq
  rw [restoreReal_crossingCoordinates]
  unfold crossingCoordinates
  ring

private theorem crossingChart_map_source (σ : ℝ) {z : ℂ} (hz : 0 < σ*z.im) :
    0 < restoreImagSq (crossingCoordinates z) := by
  rw [restoreImagSq_crossingCoordinates]
  have hIm : z.im ≠ 0 := by intro h; rw [h,mul_zero] at hz; exact lt_irrefl _ hz
  exact sq_pos_of_ne_zero hIm

private theorem crossingChart_map_target (σ : ℝ) (hσ : σ=1 ∨ σ = -1)
    {p : ℝ × ℝ} (hp : 0 < restoreImagSq p) :
    0 < σ * (restoreCrossingPoint σ p).im := by
  rcases hσ with rfl | rfl <;> simp [restoreCrossingPoint,Real.sqrt_pos.2 hp]

private theorem crossingChart_left_inv (σ : ℝ) (hσ : σ=1 ∨ σ = -1)
    {z : ℂ} (hz : 0 < σ*z.im) : restoreCrossingPoint σ (crossingCoordinates z) = z := by
  apply Complex.ext
  · exact restoreReal_crossingCoordinates z
  · change σ*Real.sqrt (restoreImagSq (crossingCoordinates z)) = z.im
    rw [restoreImagSq_crossingCoordinates,Real.sqrt_sq_eq_abs]
    rcases hσ with rfl | rfl
    · rw [one_mul] at hz ⊢
      exact abs_of_pos hz
    · rw [neg_one_mul] at hz ⊢
      rw [abs_of_neg (neg_pos.mp hz),neg_neg]

private theorem crossingChart_right_inv (σ : ℝ) (hσ : σ=1 ∨ σ = -1)
    {p : ℝ × ℝ} (hp : 0 < restoreImagSq p) : crossingCoordinates (restoreCrossingPoint σ p) = p := by
  have hσ' : σ^2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hSq : (σ * Real.sqrt (restoreImagSq p))^2 = restoreImagSq p := by
    rw [mul_pow,hσ',one_mul,Real.sq_sqrt hp.le]
  apply Prod.ext
  · change (restoreReal p-1/2)^2+(σ*Real.sqrt (restoreImagSq p))^2-9/16 = p.1
    rw [hSq]
    unfold restoreImagSq
    ring
  · change (restoreReal p+1/2)^2+(σ*Real.sqrt (restoreImagSq p))^2-9/16 = p.2
    rw [hSq]
    unfold restoreImagSq restoreReal
    ring

private def crossingChart (σ : ℝ) (hσ : σ=1 ∨ σ = -1) : OpenPartialHomeomorph ℂ (ℝ × ℝ) where
  toPartialEquiv :=
    { toFun := crossingCoordinates
      invFun := restoreCrossingPoint σ
      source := {z | 0 < σ*z.im}
      target := {p | 0 < restoreImagSq p}
      map_source' := fun _ => crossingChart_map_source σ
      map_target' := fun _ => crossingChart_map_target σ hσ
      left_inv' := fun _ => crossingChart_left_inv σ hσ
      right_inv' := fun _ => crossingChart_right_inv σ hσ }
  open_source := by exact isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)
  open_target := by
    apply isOpen_lt continuous_const
    unfold restoreImagSq restoreReal
    fun_prop
  continuousOn_toFun := by
    apply Continuous.continuousOn
    unfold crossingCoordinates
    fun_prop
  continuousOn_invFun := by
    apply Continuous.continuousOn
    change Continuous (Complex.equivRealProdCLM.symm ∘
      (fun p : ℝ × ℝ => (restoreReal p,σ*Real.sqrt (restoreImagSq p))))
    apply Complex.equivRealProdCLM.symm.continuous.comp
    unfold restoreImagSq restoreReal
    fun_prop

private def upperCrossing : ℂ := ⟨0,Real.sqrt (5/16)⟩
private def lowerCrossing : ℂ := ⟨0,-Real.sqrt (5/16)⟩

theorem four_puncture_circles_intersection :
    leftFourPunctureCircle ∩ rightFourPunctureCircle = {upperCrossing,lowerCrossing} := by
  ext z
  have hSqrt : (Real.sqrt (5/16))^2 = 5/16 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    have hL : (z.re+1/2)^2+z.im^2=9/16 := h.1
    have hR : (z.re-1/2)^2+z.im^2=9/16 := h.2
    have hx : z.re=0 := by nlinarith only [hL,hR]
    rw [hx] at hL
    have hprod : (z.im-Real.sqrt (5/16))*(z.im+Real.sqrt (5/16))=0 := by
      nlinarith only [hL,hSqrt]
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl (Complex.ext hx (sub_eq_zero.mp h))
    · exact Or.inr (show z ∈ ({lowerCrossing} : Set ℂ) from
        mem_singleton_iff.mpr (Complex.ext hx (eq_neg_of_add_eq_zero_left h)))
  · intro h
    rcases h with h | h
    · have hz : z = upperCrossing := h
      subst z
      constructor <;> change _ = (9/16 : ℝ) <;> dsimp only [upperCrossing] <;> rw [hSqrt] <;> norm_num
    · have hz : z = lowerCrossing := h
      subst z
      constructor <;> change _ = (9/16 : ℝ) <;> dsimp only [lowerCrossing] <;> rw [neg_sq,hSqrt] <;> norm_num

private theorem crossingChart_transverse (σ : ℝ) (hσ : σ=1 ∨ σ = -1)
    (z : ℂ) (hS : 0 < σ*z.im) (hL : z ∈ leftFourPunctureCircle)
    (hR : z ∈ rightFourPunctureCircle) :
    CrossAt leftFourPunctureCircle rightFourPunctureCircle z := by
  refine ⟨crossingChart σ hσ,hS,?_,fun x _ => ?_⟩
  · change crossingCoordinates z = (0,0)
    exact Prod.ext (sub_eq_zero.mpr hR) (sub_eq_zero.mpr hL)
  · exact ⟨sub_eq_zero.symm,sub_eq_zero.symm⟩

/-- Both crossings are transverse in actual complex coordinate charts.
The left circle separates the original first pair of punctures, and
the right circle separates the second pair. -/
theorem four_puncture_model_two_crossings :
    ∃ p q : ℂ, p ≠ q ∧ leftFourPunctureCircle ∩ rightFourPunctureCircle = {p,q} ∧
      CrossAt leftFourPunctureCircle rightFourPunctureCircle p ∧
      CrossAt leftFourPunctureCircle rightFourPunctureCircle q ∧
      (-1 : ℂ) ∈ leftFourPunctureInside ∧ (0 : ℂ) ∈ leftFourPunctureInside ∧
      (1 : ℂ) ∉ leftFourPunctureInside ∧
      (1 : ℂ) ∈ rightFourPunctureInside ∧ (0 : ℂ) ∈ rightFourPunctureInside ∧
      (-1 : ℂ) ∉ rightFourPunctureInside := by
  have hPos : 0 < Real.sqrt (5/16) := Real.sqrt_pos.2 (by norm_num)
  have hNe : upperCrossing ≠ lowerCrossing := by
    intro h
    have h' := congrArg Complex.im h
    change Real.sqrt (5/16) = -Real.sqrt (5/16) at h'
    linarith
  have hUpper : upperCrossing ∈ leftFourPunctureCircle ∩ rightFourPunctureCircle :=
    four_puncture_circles_intersection.symm ▸ Or.inl rfl
  have hLower : lowerCrossing ∈ leftFourPunctureCircle ∩ rightFourPunctureCircle :=
    four_puncture_circles_intersection.symm ▸ Or.inr rfl
  refine ⟨upperCrossing,lowerCrossing,hNe,four_puncture_circles_intersection,
    crossingChart_transverse 1 (Or.inl rfl) _ (by simp [upperCrossing])
      hUpper.1 hUpper.2,
    crossingChart_transverse (-1) (Or.inr rfl) _ (by simp [lowerCrossing])
      hLower.1 hLower.2,?_⟩
  norm_num [leftFourPunctureInside,rightFourPunctureInside]

open WP.External.ShortLoopStraighteningGeometry
open WP.Topology.PlanarJordanBridge (circleParam continuous_circleParam circleParam_closes
  circleParam_injOn circleParam_surjOn)

private def roundFourPunctureLoop (c : ℝ) : ClosedLoop ℂ where
  map := ⟨fun t => (c : ℂ) + (3/4 : ℝ) • (circleParam (t : ℝ)).val,by
    have hC : Continuous (fun t : unitInterval => (circleParam (t : ℝ)).val) :=
      continuous_subtype_val.comp (continuous_circleParam.comp continuous_subtype_val)
    have hScale : Continuous (fun _ : unitInterval => (3/4 : ℝ)) := continuous_const
    exact continuous_const.add (hScale.smul hC)⟩
  closed := by
    change (c:ℂ)+(3/4:ℝ) • (circleParam 0).val = (c:ℂ)+(3/4:ℝ) • (circleParam 1).val
    rw [circleParam_closes]

private theorem unscaleFourPunctureLoop (c : ℝ) (t : unitInterval) :
    (4/3 : ℝ) • ((roundFourPunctureLoop c).map t - (c : ℂ)) = (circleParam (t : ℝ)).val := by
  change (4/3 : ℝ) • ((c:ℂ)+(3/4 : ℝ) • (circleParam (t:ℝ)).val - (c:ℂ)) = _
  rw [add_sub_cancel_left,smul_smul,show (4/3 : ℝ)*(3/4)=1 by norm_num,one_smul]

private theorem roundFourPunctureLoop_simple (c : ℝ) : (roundFourPunctureLoop c).Simple := by
  intro s hs t ht hEq
  apply Subtype.ext
  apply circleParam_injOn (show (s : ℝ) ∈ Ico 0 1 from ⟨s.property.1,hs.2⟩)
    (show (t : ℝ) ∈ Ico 0 1 from ⟨t.property.1,ht.2⟩)
  apply Subtype.ext
  rw [← unscaleFourPunctureLoop c s,← unscaleFourPunctureLoop c t,hEq]

private theorem roundFourPunctureLoop_trace (c : ℝ) :
    (roundFourPunctureLoop c).trace = {z | (z.re-c)^2+z.im^2=9/16} := by
  have hn (z : ℂ) : ‖z-(c:ℂ)‖^2 = (z.re-c)^2+z.im^2 := by
    rw [Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,sub_zero,pow_two]
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    have hs : ‖(circleParam (t:ℝ)).val‖=1 :=
      mem_sphere_zero_iff_norm.mp (circleParam (t:ℝ)).property
    have hZ : ‖(roundFourPunctureLoop c).map t-(c:ℂ)‖ = 3/4 := by
      change ‖(c:ℂ)+(3/4:ℝ) • (circleParam (t:ℝ)).val - (c:ℂ)‖ = _
      rw [add_sub_cancel_left,norm_smul,hs,mul_one,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (3/4:ℝ))]
    change (((roundFourPunctureLoop c).map t).re-c)^2 + ((roundFourPunctureLoop c).map t).im^2 = _
    rw [← hn,hZ]
    norm_num
  · intro hz
    have hz' : ‖z-(c:ℂ)‖^2=9/16 := (hn z).trans hz
    have hNm : ‖z-(c:ℂ)‖ = 3/4 := by nlinarith only [hz',norm_nonneg (z-(c:ℂ))]
    let w : Metric.sphere (0:ℂ) 1 :=
      ⟨(4/3:ℝ) • (z-(c:ℂ)),by
        apply mem_sphere_zero_iff_norm.mpr
        rw [norm_smul,hNm,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (4/3:ℝ))]
        norm_num⟩
    obtain ⟨t,ht,he⟩ := circleParam_surjOn (mem_univ w)
    let u : unitInterval := ⟨t,ht⟩
    refine ⟨u,?_⟩
    change (c:ℂ)+(3/4:ℝ) • (circleParam t).val = z
    rw [he,show w.val = (4/3:ℝ) • (z-(c:ℂ)) from rfl,smul_smul,
      show (3/4:ℝ)*(4/3)=1 by norm_num,one_smul]
    abel

/-- Actual simple parameterizations of the two curves used in the
four-punctured planar model. -/
theorem four_puncture_circles_are_simple_traces :
    ∃ f g : ClosedLoop ℂ, f.Simple ∧ g.Simple ∧
      f.trace = leftFourPunctureCircle ∧ g.trace = rightFourPunctureCircle := by
  refine ⟨roundFourPunctureLoop (-1/2),roundFourPunctureLoop (1/2),
    roundFourPunctureLoop_simple _,roundFourPunctureLoop_simple _,?_ ,?_⟩
  · simpa only [leftFourPunctureCircle,neg_div,sub_neg_eq_add] using roundFourPunctureLoop_trace (-1/2)
  · exact roundFourPunctureLoop_trace (1/2)

/-- The four-punctured sphere in the chart with its fourth puncture at infinity. -/
def fourPuncturePlane : Set ℂ := {z | z ≠ -1 ∧ z ≠ 0 ∧ z ≠ 1}

theorem fourPuncturePlane_isOpen : IsOpen fourPuncturePlane :=
  isClosed_singleton.isOpen_compl.inter
    (isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl)

/-- The original left model circle avoids all four omitted ends. -/
theorem leftFourPunctureCircle_subset : leftFourPunctureCircle ⊆ fourPuncturePlane := by
  intro z hz
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩ <;> subst z <;>
    norm_num [leftFourPunctureCircle] at hz

private theorem rightFourPunctureCircle_subset : rightFourPunctureCircle ⊆ fourPuncturePlane := by
  intro z hz
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩ <;> subst z <;>
    norm_num [rightFourPunctureCircle] at hz

private def fourPunctureLift (f : ClosedLoop ℂ) (hf : f.trace ⊆ fourPuncturePlane) :
    ClosedLoop fourPuncturePlane where
  map := ⟨fun t => ⟨f.map t,hf (mem_range_self t)⟩, f.map.continuous.subtype_mk _⟩
  closed := Subtype.ext f.closed

private theorem fourPunctureLift_simple {f : ClosedLoop ℂ} (hf : f.trace ⊆ fourPuncturePlane)
    (h : f.Simple) : (fourPunctureLift f hf).Simple :=
  fun _ hs _ ht he => h hs ht (congrArg Subtype.val he)

private theorem fourPunctureLift_trace (f : ClosedLoop ℂ) (hf : f.trace ⊆ fourPuncturePlane)
    (x : fourPuncturePlane) : x ∈ (fourPunctureLift f hf).trace ↔ x.val ∈ f.trace := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,congrArg Subtype.val ht⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,Subtype.ext ht⟩

private theorem crossAt_fourPunctureLift {C D : Set ℂ} (p : fourPuncturePlane)
    (hp : CrossAt C D p.val) :
    CrossAt (Subtype.val ⁻¹' C : Set fourPuncturePlane) (Subtype.val ⁻¹' D) p := by
  obtain ⟨e,hp0,he,hChart⟩ := hp
  let : Nonempty fourPuncturePlane := ⟨p⟩
  let j := fourPuncturePlane_isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : fourPuncturePlane → ℂ)
  refine ⟨j.trans e,?_,?_,fun x hx => ?_⟩
  · change p ∈ j.source ∧ p.val ∈ e.source
    exact ⟨mem_univ _,hp0⟩
  · change e p.val = (0,0)
    exact he
  · change (x.val ∈ C ↔ (e x.val).2 = 0) ∧ (x.val ∈ D ↔ (e x.val).1 = 0)
    exact hChart x.val hx.2

/-- The two stock simple loops live on the actual four-punctured surface
and have exactly two transverse intersections there. -/
theorem four_puncture_simple_loops_two_crossings :
    ∃ f g : ClosedLoop fourPuncturePlane, f.Simple ∧ g.Simple ∧
      ∃ p q : fourPuncturePlane, p ≠ q ∧ f.trace ∩ g.trace = {p,q} ∧
        CrossAt f.trace g.trace p ∧ CrossAt f.trace g.trace q ∧
        f.trace = Subtype.val ⁻¹' leftFourPunctureCircle ∧
        g.trace = Subtype.val ⁻¹' rightFourPunctureCircle := by
  obtain ⟨f,g,hf,hg,hfC,hgC⟩ := four_puncture_circles_are_simple_traces
  obtain ⟨p,q,hne,hMeet,hp,hq,_⟩ := four_puncture_model_two_crossings
  have hpL := (show p ∈ leftFourPunctureCircle ∩ rightFourPunctureCircle from
    hMeet.symm ▸ Or.inl rfl).1
  have hqL := (show q ∈ leftFourPunctureCircle ∩ rightFourPunctureCircle from
    hMeet.symm ▸ Or.inr rfl).1
  let p' : fourPuncturePlane := ⟨p,leftFourPunctureCircle_subset hpL⟩
  let q' : fourPuncturePlane := ⟨q,leftFourPunctureCircle_subset hqL⟩
  let hf' : f.trace ⊆ fourPuncturePlane := hfC.symm ▸ leftFourPunctureCircle_subset
  let hg' : g.trace ⊆ fourPuncturePlane := hgC.symm ▸ rightFourPunctureCircle_subset
  have hfTrace : (fourPunctureLift f hf').trace = Subtype.val ⁻¹' leftFourPunctureCircle := by
    ext x
    rw [fourPunctureLift_trace,hfC]
    rfl
  have hgTrace : (fourPunctureLift g hg').trace = Subtype.val ⁻¹' rightFourPunctureCircle := by
    ext x
    rw [fourPunctureLift_trace,hgC]
    rfl
  refine ⟨fourPunctureLift f hf',fourPunctureLift g hg',
    fourPunctureLift_simple hf' hf,fourPunctureLift_simple hg' hg,
    p',q',fun he => hne (congrArg Subtype.val he),?_,?_,?_,hfTrace,hgTrace⟩
  · rw [hfTrace,hgTrace,← preimage_inter,hMeet]
    ext x
    change x.val = p ∨ x.val = q ↔ x = p' ∨ x = q'
    exact ⟨fun h => h.imp Subtype.ext Subtype.ext,
      fun h => h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
  · rw [hfTrace,hgTrace]
    exact crossAt_fourPunctureLift p' hp
  · rw [hfTrace,hgTrace]
    exact crossAt_fourPunctureLift q' hq

/-- The counterclockwise replacement with the actual right-circle parameter. -/
theorem four_puncture_right_loop_parameter :
    ∃ f : ClosedLoop fourPuncturePlane, f.Simple ∧
      f.trace = Subtype.val ⁻¹' rightFourPunctureCircle ∧
      ∀ t, (f.map t).val = (1/2 : ℂ) + (3/4 : ℝ) • (circleParam (t : ℝ)).val := by
  let f := roundFourPunctureLoop (1/2)
  have hf : f.trace ⊆ fourPuncturePlane := by
    rw [roundFourPunctureLoop_trace]
    exact rightFourPunctureCircle_subset
  refine ⟨fourPunctureLift f hf,fourPunctureLift_simple hf (roundFourPunctureLoop_simple _),
    ?_,fun t => ?_⟩
  · ext x
    rw [fourPunctureLift_trace,roundFourPunctureLoop_trace]
    rfl
  · change ((1/2 : ℝ) : ℂ) + (3/4 : ℝ) • (circleParam (t : ℝ)).val = _
    push_cast
    rfl

#print axioms four_puncture_right_loop_parameter
#print axioms four_puncture_model_two_crossings
#print axioms four_puncture_circles_are_simple_traces
#print axioms four_puncture_simple_loops_two_crossings

end WP.V5.BoundaryRelabelProposal
