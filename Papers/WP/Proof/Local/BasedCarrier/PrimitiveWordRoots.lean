import Papers.WP.Proof.Local.BasedCarrier.AxisGeometry
import Papers.WP.Proof.Local.BallBorel.ClassicalRoots
import Papers.WP.Proof.Geometry.HyperbolicFreeConjugacy

/-! A normal primitive root of an ACTUAL positive-axis word has a positive
axis on that same physical line. Only the independently classical ambient
PSL primitive-power theorem is deferred; all geometric transport and length
bounds below are proved, without any subgroup SL lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.BasedCarrier
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

theorem psl_pow_smul_axis (g : PSL2) (a : ℝ → ℍ) (P : ℝ)
    (htrans : ∀ t, g • a t = a (t + P)) (n : ℕ) (t : ℝ) :
    g ^ n • a t = a (t + n * P) := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  rw [← QuotientGroup.mk_pow, mk_smul]
  exact WP.Geometry.HyperbolicModel.Axial.Uniqueness.pow_smul_axis A a P htrans n t

theorem psl_shift_of_commute (g b : PSL2) (a : ℝ → ℍ) (ha : Isometry a)
    (P : ℝ) (hP : 0 < P) (ht : ∀ t, g • a t = a (t + P))
    (hc : Commute b g) : ∃ s : ℝ, ∀ t, b • a t = a (t + s) := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  apply WP.Geometry.HyperbolicModel.FreeLoops.axes_eq_shift A a (fun t => b • a t)
    ha ((isometry_smul ℍ b).comp ha) P P hP hP ht
  intro t
  change (QuotientGroup.mk A : PSL2) • (b • a t) = b • a (t + P)
  rw [← mul_smul, hc.eq.symm, mul_smul, ht]

/-- Independently ordinary geometric root data for one actual word.
There is no carrier label, quantitative bound or tuple conclusion in this type. -/
structure WordRootData (Gamma : SurfaceGroup) (w : PSL2) where
  root : PSLAxis Gamma
  multiplicity : ℕ
  multiplicity_pos : 0 < multiplicity
  power_eq : (root.deck : PSL2) ^ multiplicity = w

theorem WordRootData.word_translates {Gamma : SurfaceGroup} {w : PSL2}
    (D : WordRootData Gamma w) (t : ℝ) : w • D.root.axis t =
      D.root.axis (t + D.multiplicity * D.root.period) := by
  calc
    w • D.root.axis t = (D.root.deck : PSL2) ^ D.multiplicity • D.root.axis t :=
      congrArg (fun g : PSL2 => g • D.root.axis t) D.power_eq.symm
    _ = _ := psl_pow_smul_axis _ _ _ D.root.translates _ t

theorem WordRootData.word_period_pos {Gamma : SurfaceGroup} {w : PSL2}
    (D : WordRootData Gamma w) : 0 < (D.multiplicity : ℝ) * D.root.period :=
  mul_pos (by exact_mod_cast D.multiplicity_pos) D.root.period_pos

theorem WordRootData.axisSet_eq {Gamma : SurfaceGroup} {w : PSL2}
    (D : WordRootData Gamma w) : axisSet w = range D.root.axis :=
  axisSet_eq_range w D.root.axis D.root.isometry _ D.word_period_pos D.word_translates

theorem exists_wordRootData (Gamma : SurfaceGroup) (w : PSL2)
    (hw : w ∈ Gamma.val.group) (hax : IsAxial w) : Nonempty (WordRootData Gamma w) := by
  obtain ⟨b, hb, m, hm, hpow⟩ :=
    BallBorel.ClassicalRoots.exists_primitive_positive_power Gamma.val.group
      Gamma.property.2 w hw (axial_ne_one hax)
  obtain ⟨a, ha, P, hP, ht⟩ := hax
  have hc : Commute b w := by rw [← hpow]; exact Commute.self_pow b m
  obtain ⟨s, hs⟩ := psl_shift_of_commute w b a ha P hP ht hc
  have hms : (m : ℝ) * s = P := by
    have hh := psl_pow_smul_axis b a s hs m 0
    rw [hpow, ht] at hh
    simpa only [zero_add] using (ha.injective hh).symm
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hsp : 0 < s := by nlinarith [hP, hms]
  refine ⟨{
    root := {
      deck := ⟨b, hb.1⟩
      axis := a
      isometry := ha
      period := s
      period_pos := hsp
      translates := hs
      primitive := ?_ }
    multiplicity := m
    multiplicity_pos := hm
    power_eq := hpow }⟩
  intro c k hk he
  apply hb.2.2 c.val c.property k hk
  exact congrArg Subtype.val he

theorem WordRootData.period_le_word_displacement {Gamma : SurfaceGroup} {w : PSL2}
    (D : WordRootData Gamma w) (z : ℍ) : D.root.period ≤ dist z (w • z) := by
  have hbound := psl_period_le_displacement w D.root.axis D.root.isometry _
    D.word_period_pos D.word_translates z
  have hm : (1 : ℝ) ≤ D.multiplicity := by exact_mod_cast D.multiplicity_pos
  exact (by nlinarith [D.root.period_pos] : D.root.period ≤
    D.multiplicity * D.root.period).trans hbound

end WP.V5.Local.BasedCarrier
