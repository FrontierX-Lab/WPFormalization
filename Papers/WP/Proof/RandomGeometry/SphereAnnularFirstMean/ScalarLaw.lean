import Papers.WP.Proof.RandomGeometry.SphereAnnularFirstMean.Nonnegative
import Papers.WP.Proof.Local.ActualAnnularSimpleMean.Nonnegative
import Papers.WP.Proof.Geometry.SimpleSmallWaist.OneEdgeKernel

/-! The original sphere first moment as a literal physical-length integral.
The test is ANY nonnegative Borel weight, including unbounded weights. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
universe u v w z
namespace WP.V5.Stage1.SphereMean
open WP.External WP.Critical WP.RandomGeometry
open WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.PositivePlanar.Weighted
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}
 (T:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H T){n:ℕ}

/-- True Fin1 change of variables and ONE physical length Jacobian. -/
theorem sphere_kernel_scalar_integral (W:ℝ)(f:ℝ→ℝ≥0∞):
    (∫⁻x:Fin 1→ℝ in {x|∀i,0≤x i},
      cutLengthTest 1 W x*f (x 0)*ENNReal.ofReal (sphereSimpleKernel G n (x 0))*ENNReal.ofReal (x 0))=
    ∫⁻L in Icc (0:ℝ) W,f L*ENNReal.ofReal (sphereSimpleKernel G n L)*ENNReal.ofReal L:=by
  have hh:=WP.V5.Stage1.SmallWaist.one_edge_scalar_integral
    (fun x:Fin 1→ℝ=>sphereSimpleKernel G n (x 0)) W f
  rw [←hh]
  apply setLIntegral_congr_fun (WP.RandomGeometry.pants_orthant_measurable 1)
  intro x hx
  simp only [Fin.prod_univ_one]
  congr 2
  by_cases h:x 0≤W
  · have he:x∈cutLengthBox 1 W:=by
      constructor
      · exact hx
      · intro i
        simpa only [Subsingleton.elim i 0] using h
    simp only [cutLengthTest,Set.indicator_of_mem he,one_mul,lengthTest,
      Set.indicator_of_mem (show x 0∈Iic W from h)]
  · have he:x∉cutLengthBox 1 W:=by intro he;exact h (he.2 0)
    simp only [cutLengthTest,Set.indicator_of_notMem he,zero_mul,lengthTest,
      Set.indicator_of_notMem (show x 0∉Iic W from h)]

include MI in
/-- Exact original raw-WP sphere simple-curve intensity, with ALL original
labels and the complementary-subset half already derived internally. -/
theorem original_simple_nn_scalar_law (hn:WP.Stable 0 n)(W:ℝ)
    (f:ℝ→ℝ≥0∞)(hf:Measurable f):
    Measurable (fun X:G.Moduli 0 n (fun _=>0)=>simpleSum H X W f) ∧
    (∫⁻X,simpleSum H X W f ∂G.wpMeasure 0 n (fun _=>0))=
      ∫⁻L in Icc (0:ℝ) W,f L*ENNReal.ofReal (sphereSimpleKernel G n L)*ENNReal.ofReal L:=by
  refine ⟨(original_simple_nn_orthant_law T MI hn W f hf).1,?_⟩
  rw [(original_simple_nn_orthant_law T MI hn W f hf).2,sphere_kernel_scalar_integral]

include MI in
/-- Exact probability normalization is the mass of the SAME WP measure. -/
theorem original_simple_nn_probability_scalar_law (hn:WP.Stable 0 n)(W:ℝ)
    (f:ℝ→ℝ≥0∞)(hf:Measurable f):
    (∫⁻X,simpleSum H X W f ∂wpProbability G 0 n)=
      (G.wpMeasure 0 n (fun _=>0) univ)⁻¹*
      ∫⁻L in Icc (0:ℝ) W,f L*ENNReal.ofReal (sphereSimpleKernel G n L)*ENNReal.ofReal L:=by
  rw [original_simple_nn_probability_orthant_law T MI hn W f hf,sphere_kernel_scalar_integral]

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.AnnularMean
variable (A:AmbientRealization H)(hcA:CompleteAmbient A)
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(Slices:ClassicalBorderedSlices W0)

include MI W0 Slices in
/-- SAME actual source geometry, all stable sphere cusp counts and ANY NN
Borel physical waist test. The marked length law is supplied internally. -/
theorem actual_simple_nn_scalar_law (hn:WP.Stable 0 n)(W:ℝ)
    (f:ℝ→ℝ≥0∞)(hf:Measurable f):
    Measurable (fun X:G.Moduli 0 n (fun _=>0)=>actualSimpleSum (A.model 0 n X) W f) ∧
    (∫⁻X,actualSimpleSum (A.model 0 n X) W f ∂G.wpMeasure 0 n (fun _=>0))=
      ∫⁻L in Icc (0:ℝ) W,f L*ENNReal.ofReal (sphereSimpleKernel G n L)*ENNReal.ofReal L:=by
  have h11:(0,n)≠(1,1):=by intro h;have hh:=congrArg Prod.fst h;omega
  have h20:(0,n)≠(2,0):=by intro h;have hh:=congrArg Prod.fst h;omega
  obtain ⟨hm,he⟩:=actual_simple_nn_integral A hcA T MI W0 Slices hn h11 h20 W f hf
  exact ⟨hm,he.trans (original_simple_nn_scalar_law T MI hn W f hf).2⟩

include MI W0 Slices in
/-- Exact actual probability law, normalized by the SAME original WP mass. -/
theorem actual_simple_nn_probability_scalar_law (hn:WP.Stable 0 n)(W:ℝ)
    (f:ℝ→ℝ≥0∞)(hf:Measurable f):
    (∫⁻X,actualSimpleSum (A.model 0 n X) W f ∂wpProbability G 0 n)=
      (G.wpMeasure 0 n (fun _=>0) univ)⁻¹*
      ∫⁻L in Icc (0:ℝ) W,f L*ENNReal.ofReal (sphereSimpleKernel G n L)*ENNReal.ofReal L:=by
  rw [wpProbability,lintegral_smul_measure,smul_eq_mul,
    (actual_simple_nn_scalar_law T MI A hcA W0 Slices hn W f hf).2]

end WP.V5.Stage1.SphereMean
