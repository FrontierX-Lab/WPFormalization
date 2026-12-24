import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.Weighted.Catalog
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.PhysicalKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.PositivePlanar.Weighted
open Set Filter MeasureTheory WP.External WP.RandomGeometry

/-- The exact scalar physical length integral, including the single length
Jacobian. The test can be any nonnegative Borel function. -/
lemma orthant_integral_scalar (P : PsiTheory) (g n k : ℕ) (T : ℝ) (f : ℝ→ℝ≥0∞) :
    generalPlanarStarOrthantIntegral P g n 1 (fun _ => k) (lengthTest T f)=
      ∫⁻L in Icc 0 T,f L*ENNReal.ofReal (oneBoundaryEnd P g (n-k) L*oneBoundaryEnd P 0 k L*L) := by
  have hfun (x : Fin 1→ℝ) :
      generalPlanarStarVolumeIntegrand P g n 1 (fun _ => k) x=
        oneBoundaryEnd P g (n-k) (x 0)*oneBoundaryEnd P 0 k (x 0) := by
    have hx : x=(fun _ => x 0) := by funext i;exact congrArg x (Subsingleton.elim i 0)
    rw [hx]
    dsimp only [generalPlanarStarVolumeIntegrand,generalPlanarStarRootLengths,
      generalPlanarStarLeafLengths,oneBoundaryEnd]
    rw [show (∑ _i : Fin 1,k)=k from Fin.sum_univ_one _]
    simp only [Fin.prod_univ_one]
  unfold generalPlanarStarOrthantIntegral
  simp_rw [hfun,Fin.prod_univ_one]
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have he := (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).symm
  have ht := he.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding
    (fun x : Fin 1→ℝ => lengthTest T f x*
      ENNReal.ofReal (oneBoundaryEnd P g (n-k) (x 0)*oneBoundaryEnd P 0 k (x 0))*ENNReal.ofReal (x 0))
    {x : Fin 1→ℝ | ∀i,0≤x i}
  have hscalar :
      (∫⁻x : Fin 1→ℝ in {x | ∀i,0≤x i},lengthTest T f x*
        ENNReal.ofReal (oneBoundaryEnd P g (n-k) (x 0)*oneBoundaryEnd P 0 k (x 0))*ENNReal.ofReal (x 0))=
      ∫⁻L in Ici 0,(Iic T).indicator f L*
        ENNReal.ofReal (oneBoundaryEnd P g (n-k) L*oneBoundaryEnd P 0 k L)*ENNReal.ofReal L := by
    simpa [e,MeasurableEquiv.piUnique,Equiv.piUnique,uniqueElim,lengthTest,Set.Ici] using ht.symm
  rw [hscalar]
  have hind : (fun L => (Iic T).indicator f L*
      ENNReal.ofReal (oneBoundaryEnd P g (n-k) L*oneBoundaryEnd P 0 k L)*ENNReal.ofReal L)=
      (Iic T).indicator (fun L => f L*
        ENNReal.ofReal (oneBoundaryEnd P g (n-k) L*oneBoundaryEnd P 0 k L)*ENNReal.ofReal L) := by
    funext L
    by_cases hL : L≤T <;> simp [Set.indicator,hL]
  rw [hind,setLIntegral_indicator measurableSet_Iic]
  have hset : Iic T∩Ici (0 : ℝ)=Icc 0 T := by ext L;simp only [mem_inter_iff,mem_Iic,mem_Ici,mem_Icc,and_comm]
  rw [hset]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro L hL
  dsimp only
  rw [mul_assoc,←ENNReal.ofReal_mul' hL.1]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) {g n : ℕ}

include T MI in
/-- Actual nonnegative finite curve sum has exactly the same physical
single-edge MI integral; no orbital expectation is assumed as a new field. -/
theorem typeSum_lintegral (hg : 2≤g) (k : ℕ) (hk : 2≤k) (hkn : k≤n)
    (L : ℝ) (f : ℝ→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻X : G.Moduli g n (fun _ => 0),typeSum H X k L f ∂wpProbability G g n)=
      (G.wpMeasure g n (fun _ => 0) univ)⁻¹*
        (Fintype.card (GeneralPlanarStarOrbit T g n 1 (fun _ => k)) : ℝ≥0∞)*
          ∫⁻t in Icc 0 L,f t*ENNReal.ofReal (oneBoundaryEnd P g (n-k) t*oneBoundaryEnd P 0 k t*t) := by
  simp_rw [typeSum_eq_star H T (by omega : 1≤g)]
  rw [generalPlanarStar_probability_lintegral T MI hg (fun _ => hk)
    (by intro h;have hn := congrArg Prod.snd h;simp only at hn;omega)
    _ (lengthTest_measurable L f hf),orthant_integral_scalar]

end WP.V5.Stage1.PositivePlanar.Weighted
