import Papers.WP.Proof.HigherOrder.V5SourcePoissonAnalyticFamily
import Math.Analysis.ComplexGermGluing

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma analytic_identity_of_real_interval (f g : ℂ → ℂ) (V : Set ℂ) (a b : ℝ)
    (hab : a < b) (hV : Convex ℝ V)
    (hcover : ∀ Y ∈ Ioo a b,(Y:ℂ) ∈ V)
    (hf : AnalyticOnNhd ℂ f V) (hg : AnalyticOnNhd ℂ g V)
    (heq : ∀ Y ∈ Ioo a b,f (Y:ℂ)=g (Y:ℂ)) : EqOn f g V := by
  let c : ℝ := (a+b)/2
  have hc : c ∈ Ioo a b := by dsimp only [c];constructor <;> linarith
  apply complex_identity_of_real_germ f g V c hf hg hV.isPreconnected (hcover c hc)
  filter_upwards [isOpen_Ioo.mem_nhds hc] with Y hY
  exact heq Y hY

/-- Restrict the source Poisson neighborhood inside another actual analytic
coefficient neighborhood, retaining the full prescribed switching segment. -/
lemma source_poisson_overlap_domain_inside (p : ℕ) (Ω U V : Set ℂ)
    (S Bc Yc : ℂ → ℂ) (ν0 νstar : ℝ)
    (hΩ : IsOpen Ω) (hcover : ∀ Y ∈ Icc (0:ℝ) y₀,(Y:ℂ) ∈ Ω)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc) (hν : 0 < νstar) (hν0 : νstar < ν0)
    (hV : IsOpen V) (hVcover : ∀ Y ∈ Icc (0:ℝ) y₀,(Y:ℂ) ∈ V) :
    ∃ ΩP : Set ℂ,IsOpen ΩP ∧ Convex ℝ ΩP ∧ ΩP ⊆ Ω ∧ ΩP ⊆ V ∧
      (∀ Y ∈ Icc (0:ℝ) (densityY (2*νstar)),(Y:ℂ) ∈ ΩP) ∧
      (∀ z ∈ ΩP,X z ∈ U ∧ ‖originPoissonParameter S z‖ < ν0) ∧
      (∀ Y ∈ Icc (0:ℝ) (densityY (2*νstar)),originPoissonParameter S Y=(density Y/2:ℂ)) := by
  obtain ⟨ΩP,hPo,_hPc,hPΩ,hPcover,hPmap,hPreal⟩ :=
    source_poisson_overlap_parameter_domain p Ω U S Bc Yc ν0 νstar hΩ hcover hsource hν hν0
  have hend := densityY_spec (2*νstar) (by positivity)
  obtain ⟨W,hWo,hWc,hWcover,hsub⟩ := gaussian_convex_segment_neighborhood 0
    (densityY (2*νstar)) (ΩP ∩ V) (hPo.inter hV)
      (fun Y hY=>⟨hPcover Y hY,hVcover Y ⟨hY.1,hY.2.trans hend.1.2.le⟩⟩)
  exact ⟨W,hWo,hWc,fun z hz=>hPΩ (hsub hz).1,fun z hz=>(hsub hz).2,
    hWcover,fun z hz=>hPmap z (hsub hz).1,hPreal⟩

/-- Literal source/Gaussian gluing; the preceding overlap identity removes
the apparent discontinuity of this totalized piecewise definition. -/
def switchingGluedFamily (ΩP : Set ℂ) (F G : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ := by
  classical
  exact fun n z=>if z ∈ ΩP then F n z else G n z

lemma switching_glued_family (ΩP ΩG : Set ℂ) (F G : ℕ → ℂ → ℂ)
    (hP : IsOpen ΩP) (hG : IsOpen ΩG)
    (hF : ∀ n,AnalyticOnNhd ℂ (F n) ΩP) (hGa : ∀ n,AnalyticOnNhd ℂ (G n) ΩG)
    (hcompat : ∀ n,EqOn (F n) (G n) (ΩP ∩ ΩG)) :
    (∀ n,AnalyticOnNhd ℂ (switchingGluedFamily ΩP F G n) (ΩP ∪ ΩG)) ∧
    (∀ n z,z ∈ ΩP → switchingGluedFamily ΩP F G n z=F n z) ∧
    (∀ n z,z ∈ ΩG → switchingGluedFamily ΩP F G n z=G n z) := by
  classical
  have hEqP (n : ℕ) (z : ℂ) (hz : z ∈ ΩP) : switchingGluedFamily ΩP F G n z=F n z :=
    ite_eq_left hz
  have hEqG (n : ℕ) (z : ℂ) (hz : z ∈ ΩG) : switchingGluedFamily ΩP F G n z=G n z := by
    by_cases hp : z ∈ ΩP
    · exact (hEqP n z hp).trans (hcompat n ⟨hp,hz⟩)
    · exact ite_eq_right hp
  refine ⟨?_,hEqP,hEqG⟩
  intro n z hz
  rcases hz with hz | hz
  · apply (hF n z hz).congr
    filter_upwards [hP.mem_nhds hz] with w hw
    exact (hEqP n w hw).symm
  · apply (hGa n z hz).congr
    filter_upwards [hG.mem_nhds hz] with w hw
    exact (hEqG n w hw).symm

end WP.HigherOrder.V5
