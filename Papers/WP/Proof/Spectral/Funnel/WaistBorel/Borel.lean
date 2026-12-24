import Papers.WP.Proof.Spectral.Funnel.WaistBorel.Dictionary
import Papers.WP.Proof.Spectral.Funnel.OrientedOrbital.Complete
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Joint Borel measurability of the ORIGINAL oriented orbital sum, using
fixed countable conjugacy indices. No summability, coarea, WP, or measurability
result field is assumed. Noncompact convergence remains a separate obligation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Spectral.FunnelWaistBorel
open Set MeasureTheory
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelPingPongProof
open WP.Geometry.ActualOrientedPrimitive
open WP.V5.Spectral.OrientedFunnel
open scoped UpperHalfPlane MatrixGroups
universe u

def classTerm (H : ℝ→ℂ) (s : ℝ) (C : WordClass) (n : ℕ) : ℂ :=
  (classLength s C:ℂ)/(2*(Real.sinh ((((n:ℝ)+1)*classLength s C)/2):ℂ))*
    H (((n:ℝ)+1)*classLength s C)

def codedOrbitalC (H : ℝ→ℂ) (s : ℝ) : ℂ :=
  ∑'C : WordClass,{C : WordClass | Active s C}.indicator
    (fun C => ∑'n : ℕ,classTerm H s C n) C

/-- Literal complex extension of the existing real orbital expression on
THE SAME full infinite-area group, with ALL original positive repetitions. -/
def complexOrbital (H : ℝ→ℂ) (s : ℝ) : ℂ :=
  if hs : 0<s then
    let _ := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two s hs)
    ∑'a : Primitive (actualFunnelGroup ⟨s,hs⟩),∑'n : ℕ,
      orientedRepetition (actualFunnelGroup ⟨s,hs⟩) H a n
  else 0

theorem complex_orbital_eq_coded (H : ℝ→ℂ) (s : Waist) :
    complexOrbital H s.val=codedOrbitalC H s.val := by
  classical
  let _ := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two s.val s.property)
  calc
    _ = ∑'a : Primitive (actualFunnelGroup s),∑'n : ℕ,
        orientedRepetition (actualFunnelGroup s) H a n := dite_eq_left s.property
    _ = ∑'a : Primitive (actualFunnelGroup s),∑'n : ℕ,
        classTerm H s.val (wordClass s a) n := by
      apply tsum_congr
      intro a
      apply tsum_congr
      intro n
      exact congrArg (fun L : ℝ => (L:ℂ)/(2*(Real.sinh ((((n:ℝ)+1)*L)/2):ℂ))*
        H (((n:ℝ)+1)*L)) (wordClass_length s a)
    _ = ∑'C : {C : WordClass // Active s.val C},∑'n : ℕ,
        classTerm H s.val C.val n :=
      (primitiveClassEquiv s).tsum_eq
        (fun C : {C : WordClass // Active s.val C} => ∑'n : ℕ,classTerm H s.val C.val n)
    _ = _ := tsum_subtype {C : WordClass | Active s.val C}
      (fun C => ∑'n : ℕ,classTerm H s.val C n)

theorem joint_complex_orbital_measurable {Ω : Type u} [MeasurableSpace Ω]
    (σ : Ω→ℝ) (hσ : Measurable σ) (H : Ω→ℝ→ℂ)
    (hH : Measurable (fun p : Ω×ℝ => H p.1 p.2)) :
    Measurable (fun x => complexOrbital (H x) (σ x)) := by
  classical
  have hc : Measurable (fun x => codedOrbitalC (H x) (σ x)) := by
    apply Measurable.tsum
    intro C
    change Measurable (fun x => if Active (σ x) C then ∑'n : ℕ,classTerm (H x) (σ x) C n else 0)
    apply Measurable.ite ((active_measurableSet C).preimage hσ) ?_ measurable_const
    apply Measurable.tsum
    intro n
    have hL := (classLength_measurable C).comp hσ
    have hv : Measurable (fun x => ((n:ℝ)+1)*classLength (σ x) C) :=
      measurable_const.mul hL
    exact ((Complex.continuous_ofReal.measurable.comp hL).div
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        ((hv.div_const 2).sinh)))).mul (hH.comp (measurable_id.prodMk hv))
  have he : (fun x => if 0<σ x then codedOrbitalC (H x) (σ x) else 0)=
      (fun x => complexOrbital (H x) (σ x)) := by
    funext x
    by_cases hx : 0<σ x
    · exact (ite_eq_left hx).trans (complex_orbital_eq_coded (H x) ⟨σ x,hx⟩).symm
    · have hz : complexOrbital (H x) (σ x)=0 := dite_eq_right hx
      exact (ite_eq_right hx).trans hz.symm
  exact he ▸ Measurable.ite (measurableSet_lt measurable_const hσ) hc measurable_const

theorem complex_orbital_measurable (H : ℝ→ℂ) (hH : Measurable H) :
    Measurable (complexOrbital H) :=
  joint_complex_orbital_measurable id measurable_id (fun _ => H) (hH.comp measurable_snd)

theorem complex_orbital_ofReal (f : ℝ→ℝ) (s : ℝ) :
    complexOrbital (fun u => (f u:ℂ)) s=(physicalOrientedOrbital f s:ℂ) := by
  classical
  by_cases hs : 0<s
  · let _ := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two s hs)
    let Rsum : ℝ := ∑'a : Primitive (actualFunnelGroup ⟨s,hs⟩),∑'n : ℕ,
      length (actualFunnelGroup ⟨s,hs⟩) a*
        f (((n:ℝ)+1)*length (actualFunnelGroup ⟨s,hs⟩) a)/
        (2*Real.sinh ((((n:ℝ)+1)*length (actualFunnelGroup ⟨s,hs⟩) a)/2))
    have hR : physicalOrientedOrbital f s=Rsum := dite_eq_left hs
    calc
      _ = ∑'a : Primitive (actualFunnelGroup ⟨s,hs⟩),∑'n : ℕ,
          orientedRepetition (actualFunnelGroup ⟨s,hs⟩) (fun u => (f u:ℂ)) a n := dite_eq_left hs
      _ = (Rsum:ℂ) := by
        change _=Complex.ofReal (∑'a : Primitive (actualFunnelGroup ⟨s,hs⟩),∑'n : ℕ,
          length (actualFunnelGroup ⟨s,hs⟩) a*
            f (((n:ℝ)+1)*length (actualFunnelGroup ⟨s,hs⟩) a)/
            (2*Real.sinh ((((n:ℝ)+1)*length (actualFunnelGroup ⟨s,hs⟩) a)/2)))
        rw [Complex.ofReal_tsum]
        apply tsum_congr
        intro a
        rw [Complex.ofReal_tsum]
        apply tsum_congr
        intro n
        simp only [orientedRepetition,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
        ring
      _ = _ := congrArg (fun r : ℝ => (r:ℂ)) hR.symm
  · have hC : complexOrbital (fun u => (f u:ℂ)) s=0 := dite_eq_right hs
    have hR : physicalOrientedOrbital f s=0 := dite_eq_right hs
    exact hC.trans (congrArg (fun r : ℝ => (r:ℂ)) hR).symm

theorem real_orbital_measurable (f : ℝ→ℝ) (hf : Measurable f) :
    Measurable (physicalOrientedOrbital f) := by
  have h := Complex.continuous_re.measurable.comp
    (complex_orbital_measurable (fun u => (f u:ℂ)) (Complex.continuous_ofReal.measurable.comp hf))
  have he : (fun s => (complexOrbital (fun u => (f u:ℂ)) s).re)=physicalOrientedOrbital f := by
    funext s
    exact congrArg Complex.re (complex_orbital_ofReal f s)
  exact he ▸ h

theorem joint_laplace_orbital_measurable :
    Measurable (fun p : ℂ×ℝ => complexOrbital
      (fun u => Complex.exp (-((p.1-1/2)*(u:ℂ)))) p.2) := by
  apply joint_complex_orbital_measurable Prod.snd measurable_snd
  fun_prop

end WP.V5.Spectral.FunnelWaistBorel
