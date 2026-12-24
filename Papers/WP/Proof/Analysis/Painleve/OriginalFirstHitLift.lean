import Papers.WP.Proof.Analysis.Painleve.ActualStateGermLift
import Papers.WP.Proof.Analysis.Painleve.PainleveOriginalFirstHit
import Papers.WP.Proof.Analysis.Painleve.GermPathEnergy

noncomputable section
namespace WP.Analysis.PainleveCutoff
open Set Filter PainleveGerms PainleveGerms.SolutionGerm
open scoped Topology NNReal

theorem stateGerm_energy (z₀ d : ℂ) (α : ℝ → ℂ × ℂ) (t : ℝ) :
    energyValue (stateGerm z₀ d α t)=stateEnergy (z₀+(t : ℂ)*d) (α t) := by
  simp only [energyValue,stateGerm_point,stateGerm_value,stateGerm_slope,PainleveMirror.energy,stateEnergy]

/-- Starting from any actual regular PI germ, a genuine continuous regular lift
exists along a finite line until its endpoint or the first value threshold.
The lifted analytic germs come from actual convergent Cauchy solutions and are
identified with an independently constructed real ODE trajectory. -/
theorem exists_regular_line_lift_until_value_threshold (A T : ℝ≥0) (d : ℂ)
    (g : SolutionGerm) (hg : Regular g) (hA : ‖value g‖<(A : ℝ)) :
    ∃ τ∈Icc 0 (T : ℝ), (0<(T : ℝ) → 0<τ) ∧ ∃ Γ : ℝ → SolutionGerm,
      Γ 0=g ∧ ContinuousOn Γ (Icc 0 τ) ∧
      (∀ t∈Icc 0 τ, (Γ t).point=g.point+(t : ℂ)*d) ∧
      (∀ t∈Icc 0 τ, Regular (Γ t)) ∧
      (∀ t∈Icc 0 τ, ‖value (Γ t)‖≤A) ∧
      (∀ t∈Ico 0 τ, ‖value (Γ t)‖<A) ∧
      (τ=T ∨ ‖value (Γ τ)‖=A) ∧
      ∀ t∈Icc 0 τ, ‖energyValue (Γ t)‖≤‖energyValue g‖+12*A*‖d‖*t := by
  obtain ⟨τ,hτ,hpos,α,h₀,_hc,hode,hbound,hbefore,hend,henergy⟩ :=
    exists_original_trajectory_until_value_threshold A T g.point d (value g,slope g) hA
  refine ⟨τ,hτ,hpos,stateGerm g.point d α,?_,stateGerm_continuousOn hode,
    (fun t _ => stateGerm_point _ _ _ t),(fun t _ => stateGerm_regular _ _ _ t),?_,?_,?_,?_⟩
  · simp only [stateGerm,Complex.ofReal_zero,zero_mul,add_zero,h₀]
    exact finiteData_self g hg
  · simpa only [stateGerm_value] using hbound
  · simpa only [stateGerm_value] using hbefore
  · simpa only [stateGerm_value] using hend
  · intro t ht
    rw [stateGerm_energy]
    exact henergy t ht

end WP.Analysis.PainleveCutoff
