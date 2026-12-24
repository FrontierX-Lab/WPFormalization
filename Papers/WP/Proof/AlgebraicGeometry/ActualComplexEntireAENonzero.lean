import Mathlib.MeasureTheory.Topology
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetRealMap

/-! Fubini along lines through one point proves almost everywhere nonvanishing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

open MeasureTheory

namespace Submersion

theorem ae_nonzero {f : RealModel e → ℂ} (hf : AnalyticOnNhd ℝ f Set.univ)
    {v : RealModel e} (hv : f v ≠ 0) : ∀ᵐ x, f x ≠ 0 := by
  have hline (x : RealModel e) : ∀ᵐ t : ℝ, f (v + t • x) ≠ 0 := by
    let g := fun t : ℝ => f (v + t • x)
    have hg : AnalyticOnNhd ℝ g Set.univ := by
      intro t _
      have h : AnalyticAt ℝ (fun r : ℝ => v + r • x) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      exact (hf _ (Set.mem_univ _)).comp h
    have h₀ : g 0 ≠ 0 := by simpa only [g,zero_smul,add_zero] using hv
    have hμ : ae (volume : Measure ℝ) ≤ codiscreteWithin (Set.univ : Set ℝ) := by
      simpa only [Measure.restrict_univ] using
        (ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ)
    exact hμ (hg.preimage_zero_mem_codiscreteWithin h₀ (Set.mem_univ _) isConnected_univ)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    (hf x (Set.mem_univ _)).continuousAt
  have hm : MeasurableSet {u : RealModel e × ℝ | f (v + u.2 • u.1) ≠ 0} :=
    (isOpen_ne_fun (hc.comp (continuous_const.add (continuous_snd.smul continuous_fst)))
      continuous_const).measurableSet
  have h : ∀ᵐ t : ℝ, ∀ᵐ x : RealModel e, f (v + t • x) ≠ 0 :=
    (Measure.ae_ae_comm (p := fun x t => f (v + t • x) ≠ 0) hm).mp
      (Eventually.of_forall hline)
  obtain ⟨t,ht,ht₀⟩ := (h.and ((Set.countable_singleton (0 : ℝ)).ae_notMem volume)).exists
  have ht' : t ≠ 0 := ht₀
  have hp := (Measure.quasiMeasurePreserving_smul (volume : Measure (RealModel e))
    (inv_ne_zero ht')).comp (quasiMeasurePreserving_add_left volume (-v))
  filter_upwards [hp.ae ht] with x hx
  simpa only [Function.comp_apply, smul_inv_smul₀ ht', add_neg_cancel_left] using hx

end Submersion

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
