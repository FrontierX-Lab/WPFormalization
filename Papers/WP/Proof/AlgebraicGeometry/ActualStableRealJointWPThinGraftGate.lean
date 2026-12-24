import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinGraftEvent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinGraftTwist

/-! Unfold a simultaneous event once at its unique first short orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open MeasureTheory Filter Set Function
open scoped ENNReal UpperHalfPlane

namespace Graft

variable {S T : Fixed} {i j : Fin S.n} {w : S.Words} {R : ℝ}
variable (hi : S.L i = 0) (hj : S.L j = 0) (h : Ends S i j w) (hR : R ≤ ShortExit.bound)

open MulAction

local notation "H" => stabilizer S.G w

variable (e : T.Words → S.Words) (B : Tests T)

def first (R : ℝ) (z : ℝ × ℝ) := (Ioo 0 R).indicator (1 : ℝ → ℝ≥0∞) z.2

include hi hj h hR in
theorem series_one (y : S.X) (hy : lengths y ∈ graft w R e B) :
    wordSeries w (first R) y = 1 := by
  obtain ⟨a,ha,_⟩ := hy
  let v : orbit S.G w := ⟨a • w,a,rfl⟩
  rw [sum_orbit,tsum_eq_single v]
  · exact indicator_of_mem ha _
  intro u hu
  exact indicator_of_notMem (fun h' => hu (Mixed.single hi hj h hR y h' ha)) _

def gate (w : S.Words) (R : ℝ) (D : Tests S) (y : S.X) :=
  first R (readWords y w) * (event D).indicator (1 : S.Q → ℝ≥0∞) (S.proj y)

theorem measurable_gate (w : S.Words) (R : ℝ) {D : Tests S} (hD : MeasurableSet D) :
    Measurable (gate w R D) :=
  ((measurable_const.indicator measurableSet_Ioo).comp (read_measurable w).snd).mul
    ((measurable_const.indicator (event_meas hD)).comp S.measurable_proj)

include hi hj h hR in
theorem unfold_graft (hB : MeasurableSet B) :
    S.ν (event (graft w R e B)) =
      ∫⁻ y, gate w R (graft w R e B) y * (word_subgroup_weight w).choose y ∂S.μ := by
  let D := graft w R e B
  let b := (event D).indicator (1 : S.Q → ℝ≥0∞)
  have hd := measurable_graft w R e hB
  rw [← lintegral_indicator_one (event_meas hd)]
  refine Eq.trans ?_ (measuredOrbitCharts_lintegral_coset_weight S.μ S.ν S.proj
    S.section_exists.choose S.measurable_proj S.section_exists.choose_spec.1
    S.section_exists.choose_spec.2 S.orbit S.preserving S.measured (H) (gate w R D) _
    (measurable_gate _ _ hd) (word_subgroup_weight w).choose_spec.1 ?_
    (word_subgroup_weight w).choose_spec.2)
  · apply lintegral_congr
    intro q
    have hp (c : S.G ⧸ (H)) : S.proj (c.out⁻¹ • S.section_exists.choose q) = q :=
      ((S.orbit _ _).mpr ⟨c.out⁻¹,rfl⟩).symm.trans (S.section_exists.choose_spec.2 q)
    simp only [gate,hp,ENNReal.tsum_mul_right]
    change b q = wordSeries w (first R) (S.section_exists.choose q) * b q
    by_cases hx : q ∈ event D
    · rw [series_one hi hj h hR e B _ hx,one_mul]
    simp [b,hx]
  intro a y
  have hp : S.proj (a • y) = S.proj y := ((S.orbit _ _).mpr ⟨a.val,rfl⟩).symm
  rw [gate,gate,hp,read_fixed]

end Graft

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
