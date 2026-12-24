import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.Objects
import Papers.WP.Proof.Spectral.Funnel.WaistBorel.Words

/-! Uniform actual deck separation at the original base frame across
the closed nonnegative-waist source family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelPingPongProof

private theorem continuous_signedCoordinate (a : Bool) : Continuous (signedCoordinate a) := by
  cases a
  · have hInv : Continuous (fun z : ℍ => (z : ℂ)⁻¹) :=
      UpperHalfPlane.continuous_coe.inv₀ (by
        intro z he
        have hi := z.im_pos
        change 0 < (z : ℂ).im at hi
        rw [he, Complex.zero_im] at hi
        exact (lt_irrefl _ hi).elim)
    change Continuous (fun z : ℍ => -((z : ℂ)⁻¹).re)
    exact (Complex.continuous_re.comp hInv).neg
  · change Continuous (fun z : ℍ => z.re)
    exact UpperHalfPlane.continuous_re

/-- The same two signed matrix sectors extend by closedness to the
literal endpoint matrices at parameter two. -/
theorem source_word_sector_closed (w : ℝ) (hw : 2 ≤ w) {x : FreeGroup Bool}
    {p : Bool × Bool} {l : List (Bool × Bool)} (h : x.toWord = p :: l) :
    WordSector w p (sourceHom w x • UpperHalfPlane.I) := by
  let T := {w : ℝ | WordSector w p (sourceHom w x • UpperHalfPlane.I)}
  have hOrbit : Continuous (fun w : ℝ => sourceHom w x • UpperHalfPlane.I) :=
    (WP.V5.Spectral.FunnelWaistBorel.sourceHom_parameter_continuous x).smul continuous_const
  have hClosed : IsClosed T :=
    isClosed_le (continuous_id.sub continuous_const)
      (((continuous_signedCoordinate p.1).comp hOrbit).const_mul (letterSign p.2))
  have hSub : Ioi (2 : ℝ) ⊆ T := by
    intro u hu
    change WordSector u p (sourceHom u x • UpperHalfPlane.I)
    rw [sourceHom_toWord,h]
    have hr := FreeGroup.isReduced_toWord (x := x)
    rw [h] at hr
    exact reduced_word_sector u hu p l hr
  exact (closure_minimal hSub hClosed) (by rw [closure_Ioi]; exact hw)

/-- The actual original I orbit has one separation radius for all source
waists, including the zero-waist group. -/
theorem sourceGroup_uniform_base_displacement :
    ∃ ρ > 0, ∀ s : ℝ≥0, ∀ a : sourceGroup s, a ≠ 1 →
      2 * ρ ≤ dist UpperHalfPlane.I ((a : SL(2, ℝ)) • UpperHalfPlane.I) := by
  let U := {z : ℍ | |signedCoordinate true z| < 1 ∧ |signedCoordinate false z| < 1}
  have hU : IsOpen U := (isOpen_lt (continuous_signedCoordinate true).abs continuous_const).inter
    (isOpen_lt (continuous_signedCoordinate false).abs continuous_const)
  have hI : UpperHalfPlane.I ∈ U := by
    simp [U,signed_coordinate_I]
  obtain ⟨R,hR,hBall⟩ := Metric.isOpen_iff.mp hU _ hI
  refine ⟨R / 2,half_pos hR,?_⟩
  intro s a ha
  let w := 2 * Real.cosh ((s : ℝ) / 4)
  have hw : 2 ≤ w := by dsimp only [w]; linarith [Real.one_le_cosh ((s : ℝ) / 4)]
  have ha' : (a : SL(2, ℝ)) ∈ (sourceHom w).range := by
    rw [sourceHom_range]
    exact a.property
  obtain ⟨x,hx⟩ := ha'
  have hx₁ : x ≠ 1 := by
    intro he
    apply ha
    apply Subtype.ext
    rw [he,map_one] at hx
    exact hx.symm
  cases hWord : x.toWord with
  | nil => exact False.elim (hx₁ (FreeGroup.toWord_eq_nil_iff.mp hWord))
  | cons p l =>
    have hSector := source_word_sector_closed w hw hWord
    rw [hx] at hSector
    by_contra! hNear
    have hz : ((a : SL(2, ℝ)) • UpperHalfPlane.I : ℍ) ∈ U := hBall (by
      rw [mem_ball,dist_comm]
      linarith only [hNear])
    have hSmall : |signedCoordinate p.1 ((a : SL(2, ℝ)) • UpperHalfPlane.I)| < 1 := by
      cases hp : p.1
      · exact hz.2
      · exact hz.1
    have hSign : letterSign p.2 * signedCoordinate p.1 ((a : SL(2, ℝ)) • UpperHalfPlane.I) ≤
        |signedCoordinate p.1 ((a : SL(2, ℝ)) • UpperHalfPlane.I)| := by
      cases hp : p.2
      · simpa only [hp,letterSign,Bool.false_eq_true,↓reduceIte,neg_one_mul] using neg_le_abs _
      · simpa only [hp,letterSign,↓reduceIte,one_mul] using le_abs_self _
    unfold WordSector at hSector
    linarith only [hSector,hw,hSmall,hSign]

end WP.V5.Spectral.SchulzeExact
