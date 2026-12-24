import Papers.WP.Proof.Spectral.Supercritical.PlanarScores.ScoreWindow
import Papers.WP.Proof.Statements.V5.DenseGeometry.Parameters

/-! Original all-type physical waist counts weighted by the source planar
cap weight 2pi(k-1). This deliberately overcounts possible nested caps. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.EligibleCapMass
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.Stage1.SinglePlanar
open scoped ENNReal _root_.Topology Classical
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    (H:HyperbolicCurveGeometry.{u,v,w} G){g n:ℕ}

/-- Every original eligible waist, with its complete source genus-zero cap-area weight.
No disjointness/retention/statistical certificate is part of this definition. -/
def eligibleCapAreaBudget (X:G.Moduli g n (fun _=>0))(tau:ℝ):ℝ:=
  2*Real.pi*∑j:Fin (n-1),((j.val:ℝ)+1)*
    (H.planarCount X (j.val+2) (physicalP*tau*((j.val:ℝ)+1)):ℝ)

lemma eligibleCapAreaBudget_nonneg (X:G.Moduli g n (fun _=>0))(tau:ℝ):
    0≤eligibleCapAreaBudget H X tau:=by
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun j _=>mul_nonneg (by positivity) (Nat.cast_nonneg _))

lemma eligibleCapAreaBudget_measurable (tau:ℝ):
    Measurable (fun X:G.Moduli g n (fun _=>0)=>eligibleCapAreaBudget H X tau):=by
  apply Measurable.const_mul
  exact Finset.measurable_sum _ (fun j _=>
    ((measurable_of_countable (fun n:ℕ=>(n:ℝ))).comp (H.measurable_planarCount g n _ _)).const_mul _)

lemma eligibleCapAreaBudget_integrable (T:MulticurveTopology.{u,v,w,z} G H)
    (MI:MirzakhaniIntegration G H T)(hg:2≤g)(tau:ℝ):
    Integrable (fun X:G.Moduli g n (fun _=>0)=>eligibleCapAreaBudget H X tau) (wpProbability G g n):=by
  apply Integrable.const_mul
  exact integrable_finsetSum _ (fun j _=>(single_planar_integrable G T MI hg _ _).const_mul _)

lemma cubic_geometric_summable (q:ℝ)(hq:q∈Ioo (0:ℝ) 1):
    Summable (fun j:ℕ=>((j:ℝ)+1)^3*q^(j+2)):=by
  have hn:‖q‖<1:=by simpa only [Real.norm_eq_abs,abs_of_pos hq.1] using hq.2
  have h0:Summable (fun j:ℕ=>q^j):=summable_geometric_of_norm_lt_one hn
  have h1:=summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have h2:=summable_pow_mul_geometric_of_norm_lt_one 2 hn
  have h3:=summable_pow_mul_geometric_of_norm_lt_one 3 hn
  have hpoly:Summable (fun j:ℕ=>((j:ℝ)+1)^3*q^j):=by
    apply (((h3.add (h2.mul_left 3)).add (h1.mul_left 3)).add h0).congr
    intro j
    simp only [pow_one]
    ring
  apply (hpoly.mul_right (q^2)).congr
  intro j
  rw [pow_add]
  ring

end WP.V5.Stage1.EligibleCapMass
