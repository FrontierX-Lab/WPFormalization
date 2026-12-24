import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.CommonLengthCoordinateDensity
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.TwistTraceCriticalFibres
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The regular branches of a one-cuff replacement carry the same
product Lebesgue measure in the two Fenchel–Nielsen coordinate systems. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Function Set MeasureTheory
open scoped ENNReal Topology

namespace WP.V5.BoundaryRelabelProposal

private theorem strictMonoOn_of_single_critical_positive_branch
    (f d : ℝ → ℝ) (hD : ∀ t, HasDerivAt f (d t) t) (hC : Continuous d)
    (hZero : {t : ℝ | d t = 0}.Subsingleton) : StrictMonoOn f {t | 0 < d t} := by
  intro a ha b hb hab
  change 0 < d a at ha
  change 0 < d b at hb
  have hPos : ∀ t ∈ Icc a b, 0 ≤ d t := by
    intro t ht
    by_contra! hn
    obtain ⟨u,hu,hdu⟩ := intermediate_value_Icc' ht.1 hC.continuousOn ⟨hn.le,ha.le⟩
    obtain ⟨v,hv,hdv⟩ := intermediate_value_Icc ht.2 hC.continuousOn ⟨hn.le,hb.le⟩
    have he := hZero (show u ∈ {t | d t = 0} from hdu) (show v ∈ {t | d t = 0} from hdv)
    have hut : u ≠ t := fun h => hn.ne (h ▸ hdu)
    exact hut (le_antisymm hu.2 (he ▸ hv.1))
  have hFD : Differentiable ℝ f := fun t => (hD t).differentiableAt
  have hMono : MonotoneOn f (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hFD.continuous.continuousOn hFD.differentiableOn
      (fun x hx => (hD x).deriv.symm ▸ hPos x (interior_subset hx))
  have hNear : {t | 0 < d t} ∈ 𝓝 a := (isOpen_lt continuous_const hC).mem_nhds ha
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hNear
  let v := a + min (ε/2) ((b-a)/2)
  have hVol : 0 < v - a := by dsimp only [v]; rw [add_sub_cancel_left]; positivity
  have hav : a < v := sub_pos.mp hVol
  have hvb : v ≤ b := by
    have h := min_le_right (ε/2) ((b-a)/2)
    dsimp only [v]
    linarith
  have hMonoNear : StrictMonoOn f (Icc a v) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a v) hFD.continuous.continuousOn
    intro x hx
    rw [(hD x).deriv]
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (interior_subset hx).1)]
    have hxv := (interior_subset hx).2
    have h := min_le_left (ε/2) ((b-a)/2)
    dsimp only [v] at hxv
    linarith
  exact (hMonoNear (left_mem_Icc.mpr hav.le) (right_mem_Icc.mpr hav.le) hav).trans_le
    (hMono (⟨hav.le,hvb⟩ : v ∈ Icc a b) (right_mem_Icc.mpr hab.le) hvb)

theorem fibre_injective_on_critical_sign_branches (f d : ℝ → ℝ)
    (hD : ∀ t, HasDerivAt f (d t) t) (hC : Continuous d)
    (hZero : {t : ℝ | d t = 0}.Subsingleton) :
    InjOn f {t | 0 < d t} ∧ InjOn f {t | d t < 0} := by
  refine ⟨(strictMonoOn_of_single_critical_positive_branch f d hD hC hZero).injOn,?_⟩
  have hNegZero : {t : ℝ | -d t = 0}.Subsingleton := by simpa only [neg_eq_zero] using hZero
  have hNeg := (strictMonoOn_of_single_critical_positive_branch
    (fun t => -f t) (fun t => -d t) (fun t => (hD t).neg) hC.neg hNegZero).injOn
  intro a ha b hb he
  apply hNeg (x₁ := a) (x₂ := b)
  · exact (neg_pos.mpr (show d a < 0 from ha))
  · exact (neg_pos.mpr (show d b < 0 from hb))
  · exact congrArg Neg.neg he

variable {X : Type*} [MeasurableSpace X]

private abbrev CuffCoordinates (X : Type*) := (X × ℝ) × ℝ

private def lengthReadout (f : X × ℝ → ℝ → ℝ) (p : CuffCoordinates X) :
    CuffCoordinates X := (p.1,f p.1 p.2)

/-- On any jointly regular branch, the transition itself preserves
ordinary coordinate measure. The common derivative descends automatically
through the Borel embedding into the two-length coordinates. -/
theorem elementary_move_branch_measurePreserving
    [StandardBorelSpace (CuffCoordinates X)]
    (μ : Measure X) [SFinite μ] (f₀ f₁ d₀ d₁ : X × ℝ → ℝ → ℝ)
    (E : CuffCoordinates X ≃ᵐ CuffCoordinates X)
    (U₀ U₁ : Set (CuffCoordinates X)) (hU₀ : MeasurableSet U₀) (hU₁ : MeasurableSet U₁)
    (hU : E '' U₀ = U₁)
    (hF₀ : Measurable (lengthReadout f₀)) (hF₁ : Measurable (lengthReadout f₁))
    (hd₀ : Measurable (fun p : CuffCoordinates X => d₀ p.1 p.2))
    (hd₁ : Measurable (fun p : CuffCoordinates X => d₁ p.1 p.2))
    (hD₀ : ∀ x t, (x,t) ∈ U₀ → HasDerivAt (f₀ x) (d₀ x t) t)
    (hD₁ : ∀ x t, (x,t) ∈ U₁ → HasDerivAt (f₁ x) (d₁ x t) t)
    (hInj₀ : ∀ x, InjOn (f₀ x) (Prod.mk x ⁻¹' U₀))
    (hInj₁ : ∀ x, InjOn (f₁ x) (Prod.mk x ⁻¹' U₁))
    (hComm : ∀ p ∈ U₀, lengthReadout f₀ p = swapLastReal (lengthReadout f₁ (E p)))
    (hReciprocal : ∀ p ∈ U₀, |d₀ p.1 p.2| = |d₁ (E p).1 (E p).2|)
    (hNZ₀ : ∀ p ∈ U₀, d₀ p.1 p.2 ≠ 0)
    (hNZ₁ : ∀ p ∈ U₁, d₁ p.1 p.2 ≠ 0) :
    MeasurePreserving E (((μ.prod volume).prod volume).restrict U₀)
      (((μ.prod volume).prod volume).restrict U₁) := by
  let F₀ := lengthReadout f₀
  let F₁ := lengthReadout f₁
  let M₀ := ((μ.prod volume).prod volume).restrict U₀
  let M₁ := ((μ.prod volume).prod volume).restrict U₁
  let V := F₀ '' U₀
  have hInj (f : X × ℝ → ℝ → ℝ) {U : Set (CuffCoordinates X)}
      (hf : ∀ x, InjOn (f x) (Prod.mk x ⁻¹' U)) : InjOn (lengthReadout f) U := by
    intro p hp q hq h
    obtain ⟨x,s⟩ := p
    obtain ⟨y,t⟩ := q
    have hxy : x = y := congrArg Prod.fst h
    subst y
    exact Prod.ext rfl (hf x hp hq (congrArg Prod.snd h))
  have hF₀inj := hInj f₀ hInj₀
  have hF₁inj := hInj f₁ hInj₁
  let : StandardBorelSpace U₀ := hU₀.standardBorel
  let G₀ : U₀ → CuffCoordinates X := F₀ ∘ Subtype.val
  have hG₀ : MeasurableEmbedding G₀ := (hF₀.comp measurable_subtype_coe).measurableEmbedding
    (fun p q hep => Subtype.ext (hF₀inj p.property q.property hep))
  have hV : MeasurableSet V := hU₀.image_of_measurable_injOn hF₀ hF₀inj
  obtain ⟨J,hJ,hJ₀⟩ := hG₀.exists_measurable_extend
    (ENNReal.measurable_ofReal.comp (hd₀.comp measurable_subtype_coe).abs)
    (fun _ => ⟨0⟩)
  have hJac₀ (p : CuffCoordinates X) (hp : p ∈ U₀) :
      J (F₀ p) = ENNReal.ofReal |d₀ p.1 p.2| := congrFun hJ₀ ⟨p,hp⟩
  have hJac₁ (q : CuffCoordinates X) (hq : q ∈ U₁) :
      J (swapLastReal (F₁ q)) = ENNReal.ofReal |d₁ q.1 q.2| := by
    rw [← hU] at hq
    obtain ⟨p,hp,rfl⟩ := hq
    rw [← hComm p hp,hJac₀ p hp,hReciprocal p hp]
  have hImg₁ : F₁ '' U₁ = swapLastReal ⁻¹' V := by
    have hSwap : swapLastReal '' (F₁ '' U₁) = V := by
      rw [← hU,image_image,image_image]
      exact Set.image_congr (fun p hp => (hComm p hp).symm)
    rw [← hSwap,preimage_image_eq _ swapLastReal.injective]
  have hCommon := common_length_coordinate_pushforward_eq μ f₀ f₁ d₀ d₁ U₀ U₁ V hU₀ hU₁ hV
    rfl hImg₁ hF₀ hF₁ hd₀ hd₁ (fun x t hp => (hD₀ x t hp).hasDerivWithinAt)
    (fun x t hp => (hD₁ x t hp).hasDerivWithinAt) hInj₀ hInj₁ J hJ hJac₀ hJac₁ hNZ₀ hNZ₁
  let F₁' := (swapLastReal : CuffCoordinates X ≃ᵐ CuffCoordinates X) ∘ F₁
  have hF₁' : Measurable F₁' := swapLastReal.measurable.comp hF₁
  have hF₁'inj : InjOn F₁' U₁ := swapLastReal.injective.comp_injOn hF₁inj
  refine ⟨E.measurable,Measure.ext fun S hS => ?_⟩
  let W := F₁' '' (S ∩ U₁)
  have hW : MeasurableSet W := (hS.inter hU₁).image_of_measurable_injOn hF₁'
    (hF₁'inj.mono inter_subset_right)
  have hPre₁ : F₁' ⁻¹' W ∩ U₁ = S ∩ U₁ := by
    ext q
    constructor
    · rintro ⟨⟨p,⟨hpS,hp₁⟩,he⟩,hq⟩
      exact ⟨(hF₁'inj hp₁ hq he) ▸ hpS,hq⟩
    · rintro ⟨hqS,hq⟩
      exact ⟨⟨q,⟨hqS,hq⟩,rfl⟩,hq⟩
  have hPre₀ : F₀ ⁻¹' W ∩ U₀ = E ⁻¹' S ∩ U₀ := by
    ext p
    constructor
    · rintro ⟨hp,hp₀⟩
      have hEp : E p ∈ U₁ := hU ▸ mem_image_of_mem E hp₀
      have he : F₀ p = F₁' (E p) := hComm p hp₀
      have hpW : F₁' (E p) ∈ W := by rw [← he]; exact hp
      have hh : E p ∈ F₁' ⁻¹' W ∩ U₁ := ⟨hpW,hEp⟩
      exact ⟨(hPre₁ ▸ hh).1,hp₀⟩
    · rintro ⟨hp,hp₀⟩
      have hEp : E p ∈ U₁ := hU ▸ mem_image_of_mem E hp₀
      refine ⟨?_,hp₀⟩
      change F₀ p ∈ W
      rw [show F₀ p = F₁' (E p) from hComm p hp₀]
      exact (hPre₁.symm ▸ (show E p ∈ S ∩ U₁ from ⟨hp,hEp⟩)).1
  have hEq := congrArg (fun m : Measure (CuffCoordinates X) => m W) hCommon
  change (Measure.map F₀ M₀) W = (Measure.map F₁' M₁) W at hEq
  rw [Measure.map_apply hF₀ hW,Measure.map_apply hF₁' hW] at hEq
  dsimp only [M₀,M₁] at hEq
  rw [Measure.restrict_apply (hF₀ hW),Measure.restrict_apply (hF₁' hW),hPre₀,hPre₁] at hEq
  rw [Measure.map_apply E.measurable hS]
  rw [Measure.restrict_apply (E.measurable hS),Measure.restrict_apply hS]
  exact hEq

private def regularSign (b : Bool) (d : ℝ) : Prop := if b then 0 < d else d < 0

private theorem regularSign_ne {b : Bool} {d : ℝ} (h : regularSign b d) : d ≠ 0 := by
  cases b <;> simp only [regularSign, Bool.false_eq_true, ite_false, ite_true] at h
  · exact h.ne
  · exact h.ne'

private theorem exists_regularSign {d : ℝ} (hd : d ≠ 0) : ∃ b, regularSign b d := by
  rcases lt_or_gt_of_ne hd with h | h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

private theorem measurableSet_regularSign {Y : Type*} [MeasurableSpace Y]
    (d : Y → ℝ) (hd : Measurable d) (b : Bool) : MeasurableSet {p | regularSign b (d p)} := by
  cases b
  · exact measurableSet_lt hd measurable_const
  · exact measurableSet_lt measurable_const hd

private theorem injOn_of_single_critical_restrict_sign (f d : ℝ → ℝ) {S : Set ℝ} (b : Bool)
    (hD : ∀ t, HasDerivAt f (d t) t) (hCont : Continuous d)
    (hZero : {t : ℝ | d t = 0}.Subsingleton)
    (hSign : ∀ t ∈ S, regularSign b (d t)) : InjOn f S := by
  obtain ⟨hPos,hNeg⟩ := fibre_injective_on_critical_sign_branches f d hD hCont hZero
  cases b
  · exact hNeg.mono hSign
  · exact hPos.mono hSign

/-- A one-cuff change of coordinates preserves product measure whenever
the two physical length derivatives have equal magnitudes. Critical
fibres are removed by Fubini and the regular branches by their two signs.
No derivative in the unchanged coordinates is required. -/
theorem elementary_move_measurePreserving
    [StandardBorelSpace (CuffCoordinates X)]
    (μ : Measure X) [SFinite μ] (f₀ f₁ d₀ d₁ : X × ℝ → ℝ → ℝ)
    (E : CuffCoordinates X ≃ᵐ CuffCoordinates X)
    (C₀ C₁ : Set (CuffCoordinates X)) (hC₀ : MeasurableSet C₀) (hC₁ : MeasurableSet C₁)
    (hC : E '' C₀ = C₁)
    (hF₀ : Measurable (lengthReadout f₀)) (hF₁ : Measurable (lengthReadout f₁))
    (hd₀ : Measurable (fun p : CuffCoordinates X => d₀ p.1 p.2))
    (hd₁ : Measurable (fun p : CuffCoordinates X => d₁ p.1 p.2))
    (hFibre₀ : ∀ x, (∃ t, (x,t) ∈ C₀) →
      (∀ t, HasDerivAt (f₀ x) (d₀ x t) t) ∧ Continuous (d₀ x) ∧ {t | d₀ x t = 0}.Subsingleton)
    (hFibre₁ : ∀ x, (∃ t, (x,t) ∈ C₁) →
      (∀ t, HasDerivAt (f₁ x) (d₁ x t) t) ∧ Continuous (d₁ x) ∧ {t | d₁ x t = 0}.Subsingleton)
    (hComm : ∀ p ∈ C₀, lengthReadout f₀ p = swapLastReal (lengthReadout f₁ (E p)))
    (hReciprocal : ∀ p ∈ C₀, |d₀ p.1 p.2| = |d₁ (E p).1 (E p).2|) :
    MeasurePreserving E (((μ.prod volume).prod volume).restrict C₀)
      (((μ.prod volume).prod volume).restrict C₁) := by
  let m : Measure (CuffCoordinates X) := (μ.prod volume).prod volume
  let reg₀ := C₀ ∩ {p : CuffCoordinates X | d₀ p.1 p.2 ≠ 0}
  let reg₁ := C₁ ∩ {p : CuffCoordinates X | d₁ p.1 p.2 ≠ 0}
  let U₀ (b : Bool × Bool) := {p ∈ C₀ |
    regularSign b.1 (d₀ p.1 p.2) ∧ regularSign b.2 (d₁ (E p).1 (E p).2)}
  let U₁ (b : Bool × Bool) := E '' U₀ b
  have hU₀ (b) : MeasurableSet (U₀ b) := hC₀.inter ((measurableSet_regularSign _ hd₀ b.1).inter
    (measurableSet_regularSign _ (hd₁.comp E.measurable) b.2))
  have hU₁ (b) : MeasurableSet (U₁ b) := E.measurableEmbedding.measurableSet_image.mpr (hU₀ b)
  have hT (p) : p ∈ C₀ ↔ E p ∈ C₁ := by
    rw [← hC]
    exact ⟨fun hp => mem_image_of_mem E hp,fun ⟨q,hq,hqp⟩ => E.injective hqp ▸ hq⟩
  have hR (p) (hp : p ∈ C₀) : d₀ p.1 p.2 ≠ 0 ↔ d₁ (E p).1 (E p).2 ≠ 0 := by
    rw [← abs_pos,← abs_pos,hReciprocal p hp]
  have hReg : E '' reg₀ = reg₁ := by
    ext q
    obtain ⟨p,rfl⟩ := E.surjective q
    constructor
    · rintro ⟨x,⟨hx,hN⟩,he⟩
      have hp := E.injective he
      subst x
      exact ⟨(hT p).mp hx,(hR p hx).mp hN⟩
    · rintro ⟨hC,hN⟩
      have hP := (hT p).mpr hC
      exact ⟨p,⟨hP,(hR p hP).mpr hN⟩,rfl⟩
  have hCover₀ : (⋃ b, U₀ b) = reg₀ := by
    ext p
    constructor
    · rintro hp
      obtain ⟨b,hb⟩ := mem_iUnion.mp hp
      exact ⟨hb.1,regularSign_ne hb.2.1⟩
    · rintro ⟨hp,hN⟩
      obtain ⟨i,hi⟩ := exists_regularSign hN
      obtain ⟨j,hj⟩ := exists_regularSign ((hR p hp).mp hN)
      exact mem_iUnion.mpr ⟨(i,j),hp,hi,hj⟩
  have hCover₁ : (⋃ b, U₁ b) = reg₁ := by
    change (⋃ b, E '' U₀ b) = reg₁
    rw [← image_iUnion,hCover₀,hReg]
  have hSub₀ (b) : U₀ b ⊆ C₀ := fun _ h => h.1
  have hSub₁ (b) : U₁ b ⊆ C₁ := hC ▸ image_mono (hSub₀ b)
  have hN₀ (b) (p) (hp : p ∈ U₀ b) : d₀ p.1 p.2 ≠ 0 := regularSign_ne hp.2.1
  have hN₁ (b) (p) (hp : p ∈ U₁ b) : d₁ p.1 p.2 ≠ 0 := by
    obtain ⟨q,hq,rfl⟩ := hp
    exact regularSign_ne hq.2.2
  have hInj₀ (b) (x) : InjOn (f₀ x) (Prod.mk x ⁻¹' U₀ b) := by
    intro t ht u hu he
    obtain ⟨hD,hC,hZero⟩ := hFibre₀ x ⟨t,hSub₀ b ht⟩
    exact injOn_of_single_critical_restrict_sign _ _ b.1 hD hC hZero
      (fun r (hr : (x,r) ∈ U₀ b) => hr.2.1) ht hu he
  have hInj₁ (b) (x) : InjOn (f₁ x) (Prod.mk x ⁻¹' U₁ b) := by
    intro t ht u hu he
    obtain ⟨hD,hC,hZero⟩ := hFibre₁ x ⟨t,hSub₁ b ht⟩
    refine injOn_of_single_critical_restrict_sign _ _ b.2 hD hC hZero
      (fun r (hr : (x,r) ∈ U₁ b) => ?_) ht hu he
    obtain ⟨q,hq,heq⟩ := hr
    have hsg : regularSign b.2 (d₁ (E q).1 (E q).2) := hq.2.2
    rw [heq] at hsg
    exact hsg
  have hBranch (b) : MeasurePreserving E (m.restrict (U₀ b)) (m.restrict (U₁ b)) :=
    elementary_move_branch_measurePreserving μ f₀ f₁ d₀ d₁ E _ _ (hU₀ b) (hU₁ b) rfl
      hF₀ hF₁ hd₀ hd₁
      (fun x t h => (hFibre₀ x ⟨t,hSub₀ b h⟩).1 t)
      (fun x t h => (hFibre₁ x ⟨t,hSub₁ b h⟩).1 t)
      (hInj₀ b) (hInj₁ b) (fun p h => hComm p (hSub₀ b h))
      (fun p h => hReciprocal p (hSub₀ b h)) (hN₀ b) (hN₁ b)
  have hRestricted : (Measure.map E (m.restrict C₀)).restrict reg₁ =
      (m.restrict C₁).restrict reg₁ := by
    rw [← hCover₁,Measure.restrict_iUnion_congr]
    intro b
    rw [Measure.restrict_map E.measurable (hU₁ b),
      show E ⁻¹' U₁ b = U₀ b from preimage_image_eq _ E.injective,
      Measure.restrict_restrict_of_subset (hSub₀ b),
      Measure.restrict_restrict_of_subset (hSub₁ b)]
    exact (hBranch b).map_eq
  have hIgnore (C : Set (CuffCoordinates X)) (hC : MeasurableSet C) (d : X × ℝ → ℝ → ℝ)
      (hd : Measurable (fun p : CuffCoordinates X => d p.1 p.2))
      (hZero : ∀ x, (∃ t, (x,t) ∈ C) → {t | d x t = 0}.Subsingleton) :
      m.restrict (C ∩ {p | d p.1 p.2 ≠ 0}) = m.restrict C := by
    let S := C ∩ {p : CuffCoordinates X | d p.1 p.2 = 0}
    have hS : MeasurableSet S := hC.inter (measurableSet_eq_fun hd measurable_const)
    have hNull : m S = 0 := productMeasure_null_of_subsingleton_real_fibres (μ.prod volume) S hS
      (fun x t ht v hv => hZero x ⟨t,ht.1⟩ ht.2 hv.2)
    have hAE : ∀ᵐ p ∂m, p ∉ S := ae_iff.mpr (by simpa only [not_not,ofPred_mem_eq] using hNull)
    apply Measure.restrict_congr_set
    filter_upwards [hAE] with p hp
    apply propext
    change (p ∈ C ∧ d p.1 p.2 ≠ 0) ↔ p ∈ C
    exact ⟨And.left,fun h => ⟨h,fun hz => hp ⟨h,hz⟩⟩⟩
  have hIgnore₀ : m.restrict reg₀ = m.restrict C₀ :=
    hIgnore C₀ hC₀ d₀ hd₀ (fun x h => (hFibre₀ x h).2.2)
  have hIgnore₁ : m.restrict reg₁ = m.restrict C₁ :=
    hIgnore C₁ hC₁ d₁ hd₁ (fun x h => (hFibre₁ x h).2.2)
  have hRMeas : MeasurableSet reg₁ := hC₁.inter (measurableSet_eq_fun hd₁ measurable_const).compl
  have hEPre : E ⁻¹' reg₁ = reg₀ := by rw [← hReg,preimage_image_eq _ E.injective]
  rw [Measure.restrict_map E.measurable hRMeas, hEPre,
    Measure.restrict_restrict_of_subset inter_subset_left,
    Measure.restrict_restrict_of_subset inter_subset_left,hIgnore₀,hIgnore₁] at hRestricted
  exact ⟨E.measurable,hRestricted⟩

#print axioms fibre_injective_on_critical_sign_branches
#print axioms elementary_move_branch_measurePreserving
#print axioms elementary_move_measurePreserving

end WP.V5.BoundaryRelabelProposal
