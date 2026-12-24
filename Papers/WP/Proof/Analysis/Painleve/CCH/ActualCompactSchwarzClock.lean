import Papers.WP.Proof.Analysis.Painleve.CCH.ActualBulkAdiabaticBlock
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualGlobalSchwarzUnivalence

/-! The exact Schwarz clock of the already constructed same-period slow flow.
The unmodified actual discrete Q is not asserted to be conserved. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveBulkSchwarzPhase
open Complex Set Filter Metric MeasureTheory
open PainleveBulkAdiabatic PainleveGlobalPeriods PainleveUnboundedSchwarz
open PainleveFiniteBulk PainleveCompactReturn PainlevePositivePrefix
open PainleveNote9FullDomain PainleveOriginalSchwarz
open scoped _root_.Topology

/-- This q is normalized slow-flow Z(0)*J(S(0)), not the original epsilon0. -/
def slowSchwarzFrequency (s z : ℂ) : ℂ :=
  48 * (Real.pi : ℂ) * I / (5 * (z * globalOriginalJ s))

lemma unit_slow_actual_domain {ζ a B : ℝ} (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 16)
    {s z : ℂ} (hs : s ∈ fixedBulkCompact ζ) (hz : ‖z‖ = 1)
    {f : PrefixSpace} (hf : IsUnitSlowFlow a (flowRadius ζ) B (slowState s z) f)
    (t : ℝ) :
    slowPath (slowState s z) f t 0 ∈ note9FullDomain ∧
      1 / 2 ≤ ‖slowPath (slowState s z) f t 1‖ := by
  have hu := unit_slow_tube hf t
  have hu' : ‖f (prefixProjection t)‖ ≤ flowRadius ζ := by
    simpa only [slowPath, add_sub_cancel_left] using hu
  have ht := shifted_state_tube hζ hs hz hu'
  exact ⟨compactReturnDomain_subset (bulkOuter_domain hζ hζsmall ht.1), ht.2.1⟩

lemma unit_slow_schwarz_hasDerivWithinAt {ζ a B : ℝ} (hζ : 0 < ζ)
    (hζsmall : ζ ≤ 1 / 16) {s z : ℂ} (hs : s ∈ fixedBulkCompact ζ) (hz : ‖z‖ = 1)
    {f : PrefixSpace} (hf : IsUnitSlowFlow a (flowRadius ζ) B (slowState s z) f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun u : ℝ => globalOriginalSchwarz (slowPath (slowState s z) f u 0))
      ((a : ℂ) * slowSchwarzFrequency s z) (Icc (0 : ℝ) 1) t := by
  let u := slowPath (slowState s z) f
  have hdom := unit_slow_actual_domain hζ hζsmall hs hz hf t
  have hbase := compactReturnDomain_subset (bulkOuter_domain hζ hζsmall
    (fixedBulk_mem_outer hζ.le hs))
  have hJt := (globalOriginal_pair_eq_local hdom.1).1
  have hJ0 := (globalOriginal_pair_eq_local hbase).1
  have hcons := unit_slow_conserved hζ hζsmall hs hz hf t ht
  rw [← hJt, ← hJ0] at hcons
  have hJs := globalOriginalJ_ne_zero hbase.1
  have hJu := globalOriginalJ_ne_zero hdom.1.1
  have hzu : u t 1 ≠ 0 := norm_pos_iff.mp (by linarith [hdom.2])
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; norm_num)
  have hd := (globalOriginalSchwarz_hasDerivAt hdom.1.1).scomp_hasDerivWithinAt t
    (hasDerivWithinAt_pi.mp (hf.2.2.2 t ht) 0)
  convert hd using 1
  · rfl
  · change (a : ℂ) * slowSchwarzFrequency s z =
      ((a : ℂ) * (-2 * positiveNote9Period (u t 0) / u t 1)) *
        (-24 * (Real.pi : ℂ) * I / (5 * globalOriginalJ (u t 0) ^ 2))
    rw [← hJt]
    have he : ((a : ℂ) * (-2 * globalOriginalJ (u t 0) / u t 1)) *
        (-24 * (Real.pi : ℂ) * I / (5 * globalOriginalJ (u t 0) ^ 2)) =
      (a : ℂ) * (48 * (Real.pi : ℂ) * I /
        (5 * (u t 1 * globalOriginalJ (u t 0)))) := by
      field_simp [hzu, hJu]
      ring
    rw [he]
    change (a : ℂ) * slowSchwarzFrequency s z =
      (a : ℂ) * (48 * (Real.pi : ℂ) * I /
        (5 * (slowPath (slowState s z) f t 1 *
          globalOriginalJ (slowPath (slowState s z) f t 0))))
    rw [hcons]
    rfl

/-- Genuine FTC makes the actual slow Schwarz coordinate affine in unit time. -/
theorem unit_slow_schwarz_clock {ζ a B : ℝ} (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 16)
    {s z : ℂ} (hs : s ∈ fixedBulkCompact ζ) (hz : ‖z‖ = 1)
    {f : PrefixSpace} (hf : IsUnitSlowFlow a (flowRadius ζ) B (slowState s z) f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    globalOriginalSchwarz (slowPath (slowState s z) f t 0) =
      globalOriginalSchwarz s + (a : ℂ) * slowSchwarzFrequency s z * (t : ℂ) := by
  let g : ℝ → ℂ := fun u => globalOriginalSchwarz (slowPath (slowState s z) f u 0) -
    (a : ℂ) * slowSchwarzFrequency s z * (u : ℂ)
  have hd (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt g 0 (Icc (0 : ℝ) 1) u := by
    have hk := unit_slow_schwarz_hasDerivWithinAt hζ hζsmall hs hz hf hu
    have hl := ((hasDerivWithinAt_id u (Icc (0 : ℝ) 1)).ofReal_comp).const_mul
      ((a : ℂ) * slowSchwarzFrequency s z)
    convert hk.sub hl using 1
    · funext v
      rfl
    · simp only [ofReal_one, mul_one, sub_self]
  have hn := norm_image_sub_le_of_norm_deriv_le_segment' (C := (0 : ℝ)) hd
    (fun _ _ => by simp) t ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hn
  have hu0 := unit_slow_initial hf
  change g t = g 0 at hn
  dsimp [g] at hn
  rw [hu0] at hn
  simp only [slowState, Matrix.cons_val_zero, mul_zero, sub_zero] at hn
  exact sub_eq_iff_eq_add.mp hn

/-- Reparametrization retains the true physical slow time and its frequency. -/
theorem physical_slow_schwarz_clock {ζ a B : ℝ} (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 16)
    (ha : 0 < a) {s z : ℂ} (hs : s ∈ fixedBulkCompact ζ) (hz : ‖z‖ = 1)
    {f : PrefixSpace} (hf : IsUnitSlowFlow a (flowRadius ζ) B (slowState s z) f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) a) :
    globalOriginalSchwarz (slowTrajectory a (slowState s z) f t 0) =
      globalOriginalSchwarz s + slowSchwarzFrequency s z * (t : ℂ) := by
  have hu : t / a ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 ha.le, (div_le_one ha).mpr ht.2⟩
  rw [slowTrajectory, unit_slow_schwarz_clock hζ hζsmall hs hz hf hu]
  push_cast
  field_simp [(show (a : ℂ) ≠ 0 by exact_mod_cast ha.ne')]

end WP.Analysis.PainleveBulkSchwarzPhase
