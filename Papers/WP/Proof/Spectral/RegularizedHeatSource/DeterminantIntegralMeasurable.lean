import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantTimeWindow
import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-! Joint measurability for the original whole orbital integral. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w a
namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.RegularizedHeat.HeatAnalytic
open scoped _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} (W : ClassicalWPSource B)
  (Top : MulticurveTopology.{u,v,w,a} G H) (AC : AmbientCurveCompatibility A Top)

include Top AC in
/-- The genuine WP orbital heat has a jointly measurable version
on real times, agreeing everywhere on the strictly positive time axis. -/
theorem actual_wp_real_orbital_heat_time_measurable {g n : ℕ} :
    ∃ f : ℝ × G.Moduli g n (fun _=>0) → ℝ, Measurable f ∧
      ∀ (t : ℝ), 0 < t → ∀ X, f (t,X) = (actualWpFullHeatOrbital W X (t:ℂ)).re := by
  let I := Ioi (0:ℝ)
  let Ω := G.Moduli g n (fun _=>0)
  let f (t : I) (X : Ω) := (actualWpFullHeatOrbital W X (t.val:ℂ)).re
  have hf : Measurable (Function.uncurry f) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro X
      exact Complex.continuous_re.comp (continuousOn_iff_continuous_domRestrict.mp
        (actual_wp_orbital_heat_time_continuousOn W X))
    · intro t
      exact Complex.continuous_re.measurable.comp
        (actual_wp_full_heat_orbital_measurable W Top AC (t.val:ℂ)
          (by rw [Complex.ofReal_re]; exact t.property))
  let e : I × Ω → ℝ × Ω := Prod.map Subtype.val id
  have he : MeasurableEmbedding e :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).prodMap MeasurableEmbedding.id
  obtain ⟨F,hF,h⟩ := he.exists_measurable_extend hf (fun _ => ⟨0⟩)
  refine ⟨F,hF,fun t ht X => ?_⟩
  exact congrFun h (⟨t,ht⟩,X)

include Top AC in
/-- The literal split heat statistic in Appendix V.5 is a measurable
function of the original WP surface. -/
theorem actual_wp_orbital_heat_integral_measurable {g n : ℕ} :
    Measurable (actualWpOrbitalHeatIntegral W (g:=g) (n:=n)) := by
  let Ω := G.Moduli g n (fun _=>0)
  obtain ⟨f,hf,hEq⟩ := actual_wp_real_orbital_heat_time_measurable W Top AC (g:=g) (n:=n)
  have hL : StronglyMeasurable (fun X : Ω =>
      ∫ t in Ioo (0:ℝ) 1, f (t,X)/t) :=
    (hf.div measurable_fst).stronglyMeasurable.integral_prod_left'
  have hR : StronglyMeasurable (fun X : Ω =>
      ∫ t in Ioi (1:ℝ), (f (t,X)-1)/t) :=
    ((hf.sub measurable_const).div measurable_fst).stronglyMeasurable.integral_prod_left'
  have hL' (X : Ω) :
      (∫ t in Ioo (0:ℝ) 1, f (t,X)/t) =
        ∫ t in Ioo (0:ℝ) 1, (actualWpFullHeatOrbital W X (t:ℂ)).re/t := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioo] with t ht
    rw [hEq t ht.1 X]
  have hR' (X : Ω) :
      (∫ t in Ioi (1:ℝ), (f (t,X)-1)/t) =
        ∫ t in Ioi (1:ℝ), ((actualWpFullHeatOrbital W X (t:ℂ)).re-1)/t := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioi] with t ht
    rw [hEq t (zero_lt_one.trans ht) X]
  change Measurable (fun X : Ω => (∫ t in Ioo (0:ℝ) 1, (actualWpFullHeatOrbital W X (t:ℂ)).re/t) +
    ∫ t in Ioi (1:ℝ), ((actualWpFullHeatOrbital W X (t:ℂ)).re-1)/t)
  convert (hL.measurable.add hR.measurable) using 1
  ext X
  simp only [Pi.add_apply,hL',hR']

end WP.V5.Stage1.RegularizedHeat
