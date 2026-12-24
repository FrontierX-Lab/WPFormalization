import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFourEndedInterior
import Papers.WP.Proof.Topology.PlanarMarkedPointMotion

/-! A Jordan chart of the old separating curve in a four-punctured
plane can be normalized while keeping every original puncture fixed. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open Set Function Metric _root_.Topology
open WP.External.ShortLoopStraighteningGeometry
open WP.Topology.SimpleLoopPrimitive (mapLoop)
open WP.V5.Local.ConformalWitness.IntersectionCandidate
open WP.V5.Local.ConformalWitness.ActualCrossing

namespace WP.V5.BoundaryRelabelProposal

/-- Affine coordinates taking the unit circle to the original left circle. -/
def leftCircleCoordinates : ℂ ≃ₜ ℂ where
  toFun z := ((-1/2 : ℝ) : ℂ) + (3/4 : ℝ) • z
  invFun z := (4/3 : ℝ) • (z - ((-1/2 : ℝ) : ℂ))
  left_inv z := by
    dsimp only
    rw [add_sub_cancel_left,smul_smul,show (4/3 : ℝ) * (3/4) = 1 by norm_num,one_smul]
  right_inv z := by
    dsimp only
    rw [smul_smul,show (3/4 : ℝ) * (4/3) = 1 by norm_num,one_smul]
    abel
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem leftCoordinates_norm_sq (z : ℂ) :
    ‖leftCircleCoordinates.symm z‖^2 = (16/9) * ((z.re+1/2)^2 + z.im^2) := by
  change ‖(4/3 : ℝ) • (z - ((-1/2 : ℝ) : ℂ))‖^2 = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (4/3 : ℝ)),mul_pow,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  ring

theorem left_circle_eq_image :
    leftCircleCoordinates '' sphere (0 : ℂ) 1 = leftFourPunctureCircle := by
  ext z
  have h : z ∈ leftCircleCoordinates '' sphere (0 : ℂ) 1 ↔ ‖leftCircleCoordinates.symm z‖ = 1 := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [leftCircleCoordinates.symm_apply_apply]
      exact mem_sphere_zero_iff_norm.mp hx
    · intro hz
      exact ⟨leftCircleCoordinates.symm z,mem_sphere_zero_iff_norm.mpr hz,
        leftCircleCoordinates.apply_symm_apply z⟩
  rw [h]
  have hSq := leftCoordinates_norm_sq z
  change ‖leftCircleCoordinates.symm z‖ = 1 ↔ (z.re+1/2)^2 + z.im^2 = 9/16
  constructor
  · intro he
    rw [he] at hSq
    linarith
  · intro he
    rw [he] at hSq
    have hProd : (‖leftCircleCoordinates.symm z‖-1)*(‖leftCircleCoordinates.symm z‖+1)=0 := by
      nlinarith only [hSq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_right (by positivity))

/-- The three finite markers of the four-ended model are distinct. -/
theorem finiteMark_injective : Injective fourPunctureFiniteMark := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first | rfl | norm_num [fourPunctureFiniteMark] at h

/-- The left old cuff frame reads the exact radial locations of the three finite markers. -/
theorem leftCoordinates_mark (i : Fin 3) :
    ‖leftCircleCoordinates.symm (fourPunctureFiniteMark i)‖ = if i = 2 then 2 else 2/3 := by
  have h := leftCoordinates_norm_sq (fourPunctureFiniteMark i)
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  fin_cases i
  all_goals norm_num [fourPunctureFiniteMark] at h ⊢
  all_goals exact h

private theorem homeomorph_fourPuncturePlane_of_fixes_marks (E : ℂ ≃ₜ ℂ)
    (hE : ∀ i, E (fourPunctureFiniteMark i) = fourPunctureFiniteMark i) (z : ℂ) :
    z ∈ fourPuncturePlane ↔ E z ∈ fourPuncturePlane := by
  have h₀ : E (-1) = -1 := hE 0
  have h₁ : E 0 = 0 := hE 1
  have h₂ : E 1 = 1 := hE 2
  change (z ≠ -1 ∧ z ≠ 0 ∧ z ≠ 1) ↔ (E z ≠ -1 ∧ E z ≠ 0 ∧ E z ≠ 1)
  have he (w : ℂ) (hw : E w = w) : E z ≠ w ↔ z ≠ w := not_congr
    ⟨fun h => E.injective (h.trans hw.symm),fun h => (congrArg E h).trans hw⟩
  rw [he (-1) h₀,he 0 h₁,he 1 h₂]

/-- The actual Jordan chart placing the first two labelled punctures on
the bounded side admits a marked normalization to the stock old cuff. -/
theorem normalize_four_puncture_old_jordan_curve (A : ℂ ≃ₜ ℂ)
    (hAvoid : ∀ i, ‖A.symm (fourPunctureFiniteMark i)‖ ≠ 1)
    (hSide : ∀ i, ‖A.symm (fourPunctureFiniteMark i)‖ < 1 ↔ i ≠ 2) :
    ∃ E : ℂ ≃ₜ ℂ, (∀ i, E (fourPunctureFiniteMark i) = fourPunctureFiniteMark i) ∧
      E '' (A '' sphere (0 : ℂ) 1) = leftFourPunctureCircle := by
  let a := fun i => A.symm (fourPunctureFiniteMark i)
  let b := fun i => leftCircleCoordinates.symm (fourPunctureFiniteMark i)
  have hb (i) : ‖b i‖ ≠ 1 := by
    change ‖leftCircleCoordinates.symm (fourPunctureFiniteMark i)‖ ≠ 1
    rw [leftCoordinates_mark]
    split <;> norm_num
  have hS (i) : ‖a i‖ < 1 ↔ ‖b i‖ < 1 := by
    change ‖A.symm (fourPunctureFiniteMark i)‖ < 1 ↔
      ‖leftCircleCoordinates.symm (fourPunctureFiniteMark i)‖ < 1
    rw [hSide,leftCoordinates_mark]
    by_cases h : i = 2 <;> norm_num [h]
  obtain ⟨K,S,_,hSside,hFix,hMatch⟩ :=
    WP.Topology.PlanarMarkedPointMotion.exists_circle_fixed_homeomorph_matching_marks
      a b (A.symm.injective.comp finiteMark_injective)
      (leftCircleCoordinates.symm.injective.comp finiteMark_injective) hAvoid hb hS
  let E := A.symm.trans (K.trans leftCircleCoordinates)
  have hCircle : K '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      rw [show K p = p from hFix (fun h => hSside h hp)]
      exact hp
    · intro h
      exact ⟨z,h,hFix (fun hS => hSside hS h)⟩
  refine ⟨E,fun i => ?_,?_⟩
  · change leftCircleCoordinates (K (a i)) = fourPunctureFiniteMark i
    rw [hMatch]
    exact leftCircleCoordinates.apply_symm_apply _
  · have hImage : E ∘ A = leftCircleCoordinates ∘ K := by
      funext z
      change leftCircleCoordinates (K (A.symm (A z))) = _
      rw [A.symm_apply_apply]
      rfl
    rw [image_image]
    change (E ∘ A) '' sphere (0 : ℂ) 1 = _
    calc
      _ = (leftCircleCoordinates ∘ K) '' sphere (0 : ℂ) 1 := by rw [hImage]
      _ = leftCircleCoordinates '' (K '' sphere (0 : ℂ) 1) := by rw [image_image]; rfl
      _ = _ := by rw [hCircle,left_circle_eq_image]

/-- The straightened replacement's Jordan curve normalizes to the right
model circle through an ambient map fixing each of the original marks. -/
theorem normalize_four_puncture_right_jordan_curve (A : ℂ ≃ₜ ℂ)
    (h₀ : ‖A.symm 0‖ < 1) (h₁ : ‖A.symm 1‖ < 1) (hN : 1 < ‖A.symm (-1)‖) :
    ∃ E : ℂ ≃ₜ ℂ, (∀ i, E (fourPunctureFiniteMark i) = fourPunctureFiniteMark i) ∧
      E '' (A '' sphere (0 : ℂ) 1) = rightFourPunctureCircle := by
  let N := Homeomorph.neg ℂ
  let B := A.trans N
  have hAvoid (i : Fin 3) : ‖B.symm (fourPunctureFiniteMark i)‖ ≠ 1 := by
    change ‖A.symm (-(fourPunctureFiniteMark i))‖ ≠ 1
    fin_cases i
    · change ‖A.symm (-(-1 : ℂ))‖ ≠ 1
      simpa only [neg_neg] using h₁.ne
    · simpa [fourPunctureFiniteMark] using h₀.ne
    · simpa [fourPunctureFiniteMark] using hN.ne'
  have hSide (i : Fin 3) : ‖B.symm (fourPunctureFiniteMark i)‖ < 1 ↔ i ≠ 2 := by
    change ‖A.symm (-(fourPunctureFiniteMark i))‖ < 1 ↔ i ≠ 2
    fin_cases i
    · simpa [fourPunctureFiniteMark] using h₁
    · simpa [fourPunctureFiniteMark] using h₀
    · simpa [fourPunctureFiniteMark] using hN.not_gt
  obtain ⟨H,hH,hCurve⟩ := normalize_four_puncture_old_jordan_curve B hAvoid hSide
  let E := N.trans (H.trans N)
  have hH0 : H 0 = 0 := hH 1
  have hH1 : H 1 = 1 := hH 2
  have hHN : H (-1) = -1 := hH 0
  have hFix (i : Fin 3) : E (fourPunctureFiniteMark i) = fourPunctureFiniteMark i := by
    change -H (-(fourPunctureFiniteMark i)) = fourPunctureFiniteMark i
    fin_cases i <;> simp [fourPunctureFiniteMark,hH0,hH1,hHN]
  have hRight : N '' leftFourPunctureCircle = rightFourPunctureCircle := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      change (w.re+1/2)^2+w.im^2 = 9/16 at hw
      change ((-w).re-1/2)^2+(-w).im^2 = 9/16
      rw [Complex.neg_re,Complex.neg_im]
      nlinarith only [hw]
    · intro hz
      refine ⟨-z,?_,by change - -z = z; exact neg_neg z⟩
      change (z.re-1/2)^2+z.im^2 = 9/16 at hz
      change ((-z).re+1/2)^2+(-z).im^2 = 9/16
      rw [Complex.neg_re,Complex.neg_im]
      nlinarith only [hz]
  have hBImg : B '' sphere (0 : ℂ) 1 = N '' (A '' sphere (0 : ℂ) 1) := by
    rw [image_image]
    rfl
  refine ⟨E,hFix,?_⟩
  calc
    E '' (A '' sphere (0 : ℂ) 1) = N '' (H '' (N '' (A '' sphere (0 : ℂ) 1))) := by
      simp only [image_image]
      rfl
    _ = rightFourPunctureCircle := by rw [← hBImg,hCurve,hRight]

private theorem rightCircle_iff_norm (z : ℂ) :
    z ∈ rightFourPunctureCircle ↔ ‖z-(1/2 : ℂ)‖ = 3/4 := by
  have hz : ‖z-(1/2 : ℂ)‖^2 = (z.re-1/2)^2+z.im^2 := by
    rw [Complex.sq_norm]
    norm_num [Complex.normSq_apply,pow_two]
  change (z.re-1/2)^2+z.im^2 = 9/16 ↔ _
  rw [← hz]
  constructor
  · intro h
    nlinarith only [h,norm_nonneg (z-(1/2 : ℂ))]
  · intro h
    rw [h]
    norm_num

/-- The replacement has two different open sides in the actual
four-ended model, with the marked punctures kept fixed. -/
theorem four_puncture_replacement_complement_not_preconnected (A : ℂ ≃ₜ ℂ)
    (h₀ : ‖A.symm 0‖ < 1) (h₁ : ‖A.symm 1‖ < 1) (hN : 1 < ‖A.symm (-1)‖) :
    ¬ IsPreconnected ((Subtype.val ⁻¹' (A '' sphere (0 : ℂ) 1))ᶜ : Set fourPuncturePlane) := by
  obtain ⟨E,hE,hCurve⟩ := normalize_four_puncture_right_jordan_curve A h₀ h₁ hN
  let H : fourPuncturePlane ≃ₜ fourPuncturePlane :=
    E.subtype (homeomorph_fourPuncturePlane_of_fixes_marks E hE)
  let R (p : fourPuncturePlane) := ‖(H p).val - (1/2 : ℂ)‖
  have hR : Continuous R := ((continuous_subtype_val.comp H.continuous).sub continuous_const).norm
  let U : Set fourPuncturePlane := (Subtype.val ⁻¹' (A '' sphere (0 : ℂ) 1))ᶜ
  have hRead (p : fourPuncturePlane) : p ∈ U ↔ R p ≠ 3/4 := by
    apply not_congr
    change p.val ∈ A '' sphere (0 : ℂ) 1 ↔ ‖(H p).val-(1/2 : ℂ)‖ = 3/4
    rw [← rightCircle_iff_norm,← hCurve]
    exact E.injective.mem_set_image.symm
  let c : fourPuncturePlane := ⟨1/2,by norm_num [fourPuncturePlane]⟩
  let b : fourPuncturePlane := ⟨2,by norm_num [fourPuncturePlane]⟩
  have hC : R (H.symm c) = 0 := by
    change ‖(H (H.symm c)).val-(1/2 : ℂ)‖ = 0
    rw [H.apply_symm_apply]
    change ‖(1/2 : ℂ)-1/2‖ = 0
    rw [sub_self,norm_zero]
  have hB : R (H.symm b) = 3/2 := by
    change ‖(H (H.symm b)).val-(1/2 : ℂ)‖ = 3/2
    rw [H.apply_symm_apply]
    change ‖(2 : ℂ)-1/2‖ = 3/2
    rw [show (2 : ℂ)-1/2 = ((3/2 : ℝ) : ℂ) by norm_num,Complex.norm_real]
    norm_num
  have hMemC : (0 : ℝ) ∈ R '' U := ⟨H.symm c,(hRead _).mpr (by rw [hC]; norm_num),hC⟩
  have hMemB : (3/2 : ℝ) ∈ R '' U := ⟨H.symm b,(hRead _).mpr (by rw [hB]; norm_num),hB⟩
  intro hU
  have hI := isPreconnected_iff_ordConnected.mp (hU.image R hR.continuousOn)
  obtain ⟨p,hp,hpR⟩ := hI.out hMemC hMemB (show (3/4 : ℝ) ∈ Icc 0 (3/2) by norm_num)
  exact (hRead p).mp hp hpR

#print axioms four_puncture_replacement_complement_not_preconnected
#print axioms normalize_four_puncture_right_jordan_curve

/-- A fixed marked old Jordan cuff has an actual simple replacement,
with exactly the two prescribed transverse intersections. -/
theorem replacement_circle_meets_marked_original_twice (A : ℂ ≃ₜ ℂ)
    (hAvoid : ∀ i, ‖A.symm (fourPunctureFiniteMark i)‖ ≠ 1)
    (hSide : ∀ i, ‖A.symm (fourPunctureFiniteMark i)‖ < 1 ↔ i ≠ 2) :
    let C : Set fourPuncturePlane := Subtype.val ⁻¹' (A '' sphere (0 : ℂ) 1)
    ∃ g : ClosedLoop fourPuncturePlane, g.Simple ∧
      ∃ p q, p ≠ q ∧ C ∩ g.trace = {p,q} ∧ CrossAt C g.trace p ∧ CrossAt C g.trace q := by
  let C : Set fourPuncturePlane := Subtype.val ⁻¹' (A '' sphere (0 : ℂ) 1)
  obtain ⟨E,hE,hCurve⟩ := normalize_four_puncture_old_jordan_curve A hAvoid hSide
  let H : fourPuncturePlane ≃ₜ fourPuncturePlane :=
    E.subtype (homeomorph_fourPuncturePlane_of_fixes_marks E hE)
  obtain ⟨f,g,_,hg,p,q,hneq,hI,hp,hq,hLeft,_⟩ := four_puncture_simple_loops_two_crossings
  let G : C(fourPuncturePlane,fourPuncturePlane) := ⟨H.symm,H.symm.continuous⟩
  have hOld : H.symm '' f.trace = C := by
    rw [hLeft,← hCurve]
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨y,hy,hey⟩ := hz
      have he : E (H.symm z).val = z.val := congrArg Subtype.val (H.apply_symm_apply z)
      have hy0 : y = (H.symm z).val := E.injective (hey.trans he.symm)
      change (H.symm z).val ∈ A '' sphere (0 : ℂ) 1
      rw [← hy0]
      exact hy
    · intro hx
      refine ⟨H x,?_,H.symm_apply_apply x⟩
      exact ⟨x.val,hx,rfl⟩
  have hNew : (mapLoop G g).trace = H.symm '' g.trace := by
    simp only [ClosedLoop.trace,mapLoop,ContinuousMap.coe_comp,← range_comp]
    rfl
  refine ⟨mapLoop G g,fun _ hs _ ht he => hg hs ht (H.symm.injective he),
    H.symm p,H.symm q,H.symm.injective.ne hneq,?_,?_,?_⟩
  · change C ∩ (mapLoop G g).trace = _
    rw [← hOld,hNew,← image_inter H.symm.injective,hI,image_pair]
  · change CrossAt C (mapLoop G g).trace (H.symm p)
    rw [← hOld,hNew]
    exact crossAt_openEmbedding H.symm H.symm.isOpenEmbedding f.trace g.trace p hp
  · change CrossAt C (mapLoop G g).trace (H.symm q)
    rw [← hOld,hNew]
    exact crossAt_openEmbedding H.symm H.symm.isOpenEmbedding f.trace g.trace q hq

#print axioms normalize_four_puncture_old_jordan_curve
#print axioms replacement_circle_meets_marked_original_twice

end WP.V5.BoundaryRelabelProposal
