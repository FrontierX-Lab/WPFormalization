import Papers.WP.Proof.Analysis.Painleve.GermCoordinates
import Mathlib.Analysis.Calculus.Deriv.Comp

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set Filter
open scoped Topology

theorem value_continuousAt_of_regular {g : SolutionGerm} (hg : Regular g) :
    ContinuousAt value g := by
  obtain ⟨f,r,_hr,_hf,he⟩ := continuousAt_eventually_section (Γ := id) (a := g) continuousAt_id
  have hgmem := he.self_of_nhds
  have ha := (regular_iff_of_mem hgmem).mp hg
  have hvalue : value =ᶠ[𝓝 g] fun k => f k.point := by
    filter_upwards [he] with k hk
    exact value_eq_of_mem hk
  exact (ha.continuousAt.comp continuous_point.continuousAt).congr hvalue.symm

theorem slope_continuousAt_of_regular {g : SolutionGerm} (hg : Regular g) :
    ContinuousAt slope g := by
  obtain ⟨f,r,_hr,_hf,he⟩ := continuousAt_eventually_section (Γ := id) (a := g) continuousAt_id
  have hgmem := he.self_of_nhds
  have ha := (regular_iff_of_mem hgmem).mp hg
  have hslope : slope =ᶠ[𝓝 g] fun k => deriv f k.point := by
    filter_upwards [he] with k hk
    exact slope_eq_of_mem hk
  exact (ha.deriv.continuousAt.comp continuous_point.continuousAt).congr hslope.symm

/-- Along a real-parametrized actual continuation, the value derivative is the
complex PI slope multiplied by the actual base-path derivative. -/
theorem hasDerivAt_value_comp {Γ : ℝ → SolutionGerm} {t : ℝ} {d : ℂ}
    (hΓ : ContinuousAt Γ t) (hreg : Regular (Γ t))
    (hbase : HasDerivAt (fun a => (Γ a).point) d t) :
    HasDerivAt (fun a => value (Γ a)) (d * slope (Γ t)) t := by
  obtain ⟨f,r,_hr,_hf,he⟩ := continuousAt_eventually_section hΓ
  have ht := he.self_of_nhds
  have ha := (regular_iff_of_mem ht).mp hreg
  have hd := ha.differentiableAt.hasDerivAt.scomp t hbase
  rw [← slope_eq_of_mem ht] at hd
  apply (show HasDerivAt (fun a => f (Γ a).point) (d * slope (Γ t)) t from hd).congr_of_eventuallyEq
  filter_upwards [he] with a ha
  exact value_eq_of_mem ha

/-- The actual slope derivative is the original normalized PI vector field,
transported along the real base path. -/
theorem hasDerivAt_slope_comp {Γ : ℝ → SolutionGerm} {t : ℝ} {d : ℂ}
    (hΓ : ContinuousAt Γ t) (hreg : Regular (Γ t))
    (hbase : HasDerivAt (fun a => (Γ a).point) d t) :
    HasDerivAt (fun a => slope (Γ a)) (d * (6 * value (Γ t)^2 - 6*(Γ t).point)) t := by
  obtain ⟨f,r,_hr,_hf,he⟩ := continuousAt_eventually_section hΓ
  have ht := he.self_of_nhds
  have ha := (regular_iff_of_mem ht).mp hreg
  have hode := valid_ode (valid_of_mem_sectionSet ht) ha
  have hd := ha.deriv.differentiableAt.hasDerivAt.scomp t hbase
  rw [hode, ← value_eq_of_mem ht] at hd
  apply (show HasDerivAt (fun a => deriv f (Γ a).point)
    (d * (6 * value (Γ t)^2 - 6*(Γ t).point)) t from hd).congr_of_eventuallyEq
  filter_upwards [he] with a ha
  exact slope_eq_of_mem ha

/-- The true value equation, including one-sided interval endpoints. -/
theorem hasDerivWithinAt_value_comp {Γ : ℝ → SolutionGerm} {S : Set ℝ} {t : ℝ} {d : ℂ}
    (hΓ : ContinuousWithinAt Γ S t) (hreg : Regular (Γ t))
    (hbase : HasDerivWithinAt (fun a => (Γ a).point) d S t) :
    HasDerivWithinAt (fun a => value (Γ a)) (d * slope (Γ t)) S t := by
  obtain ⟨f,r,_hr,_hf,ht,he⟩ := continuousWithinAt_eventually_section hΓ
  have ha := (regular_iff_of_mem ht).mp hreg
  have hd := ha.differentiableAt.hasDerivAt.scomp_hasDerivWithinAt t hbase
  rw [← slope_eq_of_mem ht] at hd
  apply (show HasDerivWithinAt (fun a => f (Γ a).point) (d * slope (Γ t)) S t from hd).congr_of_eventuallyEq
  · filter_upwards [he] with a ha
    exact value_eq_of_mem ha
  · exact value_eq_of_mem ht

/-- The true slope equation, including one-sided interval endpoints. -/
theorem hasDerivWithinAt_slope_comp {Γ : ℝ → SolutionGerm} {S : Set ℝ} {t : ℝ} {d : ℂ}
    (hΓ : ContinuousWithinAt Γ S t) (hreg : Regular (Γ t))
    (hbase : HasDerivWithinAt (fun a => (Γ a).point) d S t) :
    HasDerivWithinAt (fun a => slope (Γ a)) (d * (6 * value (Γ t)^2 - 6*(Γ t).point)) S t := by
  obtain ⟨f,r,_hr,_hf,ht,he⟩ := continuousWithinAt_eventually_section hΓ
  have ha := (regular_iff_of_mem ht).mp hreg
  have hode := valid_ode (valid_of_mem_sectionSet ht) ha
  have hd := ha.deriv.differentiableAt.hasDerivAt.scomp_hasDerivWithinAt t hbase
  rw [hode, ← value_eq_of_mem ht] at hd
  apply (show HasDerivWithinAt (fun a => deriv f (Γ a).point)
    (d * (6 * value (Γ t)^2 - 6*(Γ t).point)) S t from hd).congr_of_eventuallyEq
  · filter_upwards [he] with a ha
    exact slope_eq_of_mem ha
  · exact slope_eq_of_mem ht

end WP.Analysis.PainleveGerms.SolutionGerm
