import Papers.WP.Proof.Spectral.ActualMovingTests.ActualEndpoint
import Papers.WP.Proof.Spectral.ActualMovingTests.PiecewiseNorm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.ActualMovingTests
open Set
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.MultiplierProperties

/-- The original actual all-R test norm, for the lawful smooth extension
already proved equal to the source function on[0,a0]. The constant is selected
before c, with both source phi-tail alternatives and the exact c^(-2R). -/
lemma lawfulXi_uniform_compactDerivativeNorm (b : HuangMultiplier) (φ : ℝ → ℝ)
    (hφ : ContDiffOn ℝ (⊤:ℕ∞) φ (Ici 0))
    (hgap : ∃ a : ℝ, 0<a ∧ ∀ t : ℝ, 0≤t → t<a → φ t=0)
    (htail : HasCompactSupport φ ∨ ∃ T V : ℝ, ∀ t : ℝ, T≤t → φ t=V) :
    ∀ R : ℕ, ∃ M : ℝ, 0<M ∧ ∀ c ∈ Ioc (0:ℝ) 1,
      compactDerivativeNorm b.endpoint R (lawfulXi b φ c)≤M/c^(2*R) := by
  intro R
  obtain ⟨a,ha,hzero⟩ := hgap
  have hJpos : MapsTo (globalInverseCoordinate b) (Ici 1) (Ici 0) :=
    fun x hx => (globalInverseCoordinate_spec b hx).1
  obtain ⟨M,hM,hbound⟩ := ScaledComposition.piecewise_quotient_compactDerivativeNorm
    (globalInverseCoordinate b) φ b.endpoint a (endpoint_gt_one b) ha
    (globalInverseCoordinate_contDiffOn_closed b) (globalInverseCoordinate_one b) hJpos
    hφ hzero htail R
  refine ⟨M,hM,?_⟩
  intro c hc
  have heq : lawfulXi b φ c = (fun x => if x≤1 then 0 else φ (globalInverseCoordinate b x/c^2)/x) := by
    funext x
    by_cases hx : x≤1
    · simp only [lawfulXi,lawfulPsi,ite_eq_left hx,zero_div]
    · simp only [lawfulXi,lawfulPsi,ite_eq_right hx]
  rw [heq]
  exact hbound c hc

#print axioms lawfulXi_uniform_compactDerivativeNorm
end WP.V5.Spectral.ActualMovingTests
