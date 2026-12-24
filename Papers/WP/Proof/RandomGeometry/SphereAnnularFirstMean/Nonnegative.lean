import Papers.WP.Proof.RandomGeometry.SphereAnnularCapCoefficients.Histogram
import Papers.WP.Proof.Local.ActualAnnularSimpleMean.OldCatalogue
import Papers.WP.Proof.Combinatorics.AnchoredMI.Measurable

/-! Exact NN first moment of the ORIGINAL complete sphere simple-curve
catalogue, for ALL nonnegative Borel physical waist tests. -/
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
open WP.V5.Stage1.SphereEdge WP.V5.Stage1.SphereAnnular WP.V5.AnnularMean
open WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.AnchoredMI WP.V5.Stage1.BoundaryGraph
variable {P:WP.PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)

/-- The actual original same-G coefficient kernel, not an estimator or
a supplied asymptotic quantity. Physical waist L is used unchanged. -/
def sphereSimpleKernel (n:ℕ)(L:ℝ):ℝ:=
  (1/2:ℝ)*(2*Real.pi^2)^(n-4)*(n.factorial:ℝ)*
    PowerSeries.coeff n
      (boundarySeries P G 0 1 (fun _=>L)*boundarySeries P G 0 1 (fun _=>L))

variable {G} {H:HyperbolicCurveGeometry.{u,v,w} G}
  (T:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H T){n:ℕ}

include MI in
/-- ALL stable genus-zero source types, ANY NN Borel physical waist test.
No boundedness, moment or integrability result is imposed as a premise. -/
theorem original_simple_nn_orthant_law (hn:WP.Stable 0 n)(W:ℝ)
    (f:ℝ→ℝ≥0∞)(hf:Measurable f):
    Measurable (fun X:G.Moduli 0 n (fun _=>0)=>simpleSum H X W f) ∧
    (∫⁻X,simpleSum H X W f ∂G.wpMeasure 0 n (fun _=>0))=
      ∫⁻x:Fin 1→ℝ in {x|∀i,0≤x i},
        cutLengthTest 1 W x*f (x 0)*ENNReal.ofReal (sphereSimpleKernel G n (x 0))*ENNReal.ofReal (x 0):=by
  let F(x:Fin 1→ℝ):ℝ≥0∞:=cutLengthTest 1 W x*f (x 0)
  have hF:Measurable F:=(cutLengthTest_measurable 1 W).mul (hf.comp (measurable_pi_apply 0))
  have h11:(0,n)≠(1,1):=by intro h;have hh:=congrArg Prod.fst h;omega
  have h20:(0,n)≠(2,0):=by intro h;have hh:=congrArg Prod.fst h;omega
  have hpos:0<n:=by change 2<2*0+n at hn;omega
  let i0:Fin n:=⟨0,hpos⟩
  constructor
  · have hh:=Finset.measurable_sum (Finset.univ:Finset (T.Orbit 0 n 1))
      (fun o _=>MI.orbitSum_measurable o F hF)
    have he:(fun X:G.Moduli 0 n (fun _=>0)=>∑o:T.Orbit 0 n 1,T.orbitSum o F X)=
        (fun X=>simpleSum H X W f):=by
      funext X
      exact old_simple_catalogue T X W f
    rwa [he] at hh
  · calc
      _=∑o:T.Orbit 0 n 1,∫⁻X,T.orbitSum o F X ∂G.wpMeasure 0 n (fun _=>0):=by
        rw [←lintegral_finsetSum _ (fun o _=>MI.orbitSum_measurable o F hF)]
        apply lintegral_congr
        intro X
        exact (old_simple_catalogue T X W f).symm
      _=∑o:T.Orbit 0 n 1,∫⁻x:Fin 1→ℝ in {x|∀i,0≤x i},
          F x*ENNReal.ofReal ((T.cut o).volumeProduct G x)*∏i,ENNReal.ofReal (x i):=by
        apply Finset.sum_congr rfl
        intro o _ho
        rw [MI.orbit_integral o hn h11 h20 F hF,sphere_cut_coefficient T o,one_mul]
      _=∫⁻x:Fin 1→ℝ in {x|∀i,0≤x i},
          ∑o:T.Orbit 0 n 1,F x*ENNReal.ofReal ((T.cut o).volumeProduct G x)*∏i,ENNReal.ofReal (x i):=
        (lintegral_finsetSum' _ (fun o _=>actual_cut_integrand_aemeasurable P G
          (T.cut o) (T.cut_stable o) F hF)).symm
      _=_:=by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (pants_orthant_measurable 1)] with x hx
        have hreal: (∑o:T.Orbit 0 n 1,(T.cut o).volumeProduct G x)=sphereSimpleKernel G n (x 0):=by
          have hh:=actual_sphere_one_edge_cap_coefficient G T i0 x hx
          simp only [sphere_cut_coefficient T,ENNReal.toReal_one,one_mul] at hh
          have he:x=(fun _:Fin 1=>x 0):=by funext i;exact congrArg x (Subsingleton.elim i 0)
          let K(y:Fin 1→ℝ):ℝ:=(1/2:ℝ)*(2*Real.pi^2)^(n-4)*(n.factorial:ℝ)*
            PowerSeries.coeff n (boundarySeries P G 0 1 y*boundarySeries P G 0 1 y)
          exact hh.trans (congrArg K he)
        rw [←Finset.sum_mul,←Finset.mul_sum]
        have hsum:(∑o:T.Orbit 0 n 1,ENNReal.ofReal ((T.cut o).volumeProduct G x))=
            ENNReal.ofReal (∑o:T.Orbit 0 n 1,(T.cut o).volumeProduct G x):=by
          exact (ENNReal.ofReal_sum_of_nonneg (fun o _=>by
            apply Finset.prod_nonneg
            intro c _hc
            exact ENNReal.toReal_nonneg)).symm
        rw [hsum,hreal]
        simp only [Fin.prod_univ_one]
        rfl

include MI in
/-- Original WP normalization, with no positive-mass assumption hidden in
the NN statement. The stable positive mass is supplied at the real/L1 stage. -/
theorem original_simple_nn_probability_orthant_law (hn:WP.Stable 0 n)(W:ℝ)
    (f:ℝ→ℝ≥0∞)(hf:Measurable f):
    (∫⁻X,simpleSum H X W f ∂wpProbability G 0 n)=
      (G.wpMeasure 0 n (fun _=>0) univ)⁻¹*
      ∫⁻x:Fin 1→ℝ in {x|∀i,0≤x i},
        cutLengthTest 1 W x*f (x 0)*ENNReal.ofReal (sphereSimpleKernel G n (x 0))*ENNReal.ofReal (x 0):=by
  rw [wpProbability,lintegral_smul_measure,smul_eq_mul,(original_simple_nn_orthant_law T MI hn W f hf).2]

end WP.V5.Stage1.SphereMean
