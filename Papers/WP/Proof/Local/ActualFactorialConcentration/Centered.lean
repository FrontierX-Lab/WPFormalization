import Papers.WP.Proof.Local.ActualFactorialConcentration.Parts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory Filter
open scoped Classical BigOperators Topology UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.FactorialConcentration
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.Factorial WP.V5.Local.SpatialInversion
open WP.V5.Local.ParabolicMean WP.V5.Local.AnnularVariance WP.V5.FiniteMean
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
 {H:HyperbolicCurveGeometry.{0,v,w} G}(A:AmbientRealization H)
 (T:MulticurveTopology.{0,v,w,z} G H)(AC:AmbientCurveCompatibility A T)
 (SB:SourceBundle A AC.complete_domain)(W0:ClassicalWPSource SB)
 (MI:MirzakhaniIntegration G H T)

include W0 MI in
/-- A genuine intermediate implication: the input is the explicit remaining
paper-OWN nonannular centered L2 limit on the literal original statistic.
It is not an external classic or a SourceBundle/result field. The annular
limit and deterministic parabolic cancellation are supplied by proved producers. -/
theorem actual_factorial_concentration_of_nonannular
    (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))(hg:Tendsto gs atTop atTop)
    (lam:ℝ)(hlam:0<lam)
    (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (N j:ℕ)(hj:0<j)(f:WindowTuple (N:ℝ) j→ℝ)(hf:Measurable f)
    (K:ℝ)(hK:0≤K)(hb:∀a,‖f a‖≤K)
    (hNonMem:∀ᶠm:ℕ in atTop,MemLp
      (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>
        originalNonannularStatistic SB (hs m) X (N:ℝ) j f)
      2 (wpProbability G (gs m) (ns m)))
    (hNon:Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),
      (originalNonannularStatistic SB (hs m) X (N:ℝ) j f-
        ∫Z:G.Moduli (gs m) (ns m) (fun _=>0),
          originalNonannularStatistic SB (hs m) Z (N:ℝ) j f
          ∂wpProbability G (gs m) (ns m))^2
      ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ))):
    (∀m,MemLp (conditionalFactorialStatistic SB (gs m) (ns m) (hs m) N j f)
      2 (wpProbability G (gs m) (ns m))) ∧
    Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),
      (conditionalFactorialStatistic SB (gs m) (ns m) (hs m) N j f X-
        ∫Z:G.Moduli (gs m) (ns m) (fun _=>0),
          conditionalFactorialStatistic SB (gs m) (ns m) (hs m) N j f Z
          ∂wpProbability G (gs m) (ns m))^2
      ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ)) := by
  let mu (m:ℕ) := wpProbability G (gs m) (ns m)
  let Ann (m:ℕ) := fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>
    originalAnnularStatistic A X (N:ℝ) j f
  let Non (m:ℕ) := fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>
    originalNonannularStatistic SB (hs m) X (N:ℝ) j f
  let Full (m:ℕ) := conditionalFactorialStatistic SB (gs m) (ns m) (hs m) N j f
  let Par (m:ℕ) := cuspCoefficient (gs m) (ns m) *
    WP.V5.Stage1.AnnularBound.parabolicWindowFibre (N:ℝ) j f
  let (m:ℕ) : IsProbabilityMeasure (mu m) := source_wp_probability (G:=G) (gs m) (ns m) (hs m)
  have hFull (m:ℕ) : MemLp (Full m) 2 (mu m) :=
    conditionalFactorialStatistic_memLp SB (gs m) (ns m) (hs m)
      (actual_wp_mass_nonzero (G:=G) (gs m) (ns m) (hs m)) N j f hf K hK hb 2
  refine ⟨hFull,?_⟩
  obtain ⟨hAnnMem,hAnn⟩ := source_annular_concentration A T AC SB MI W0
    gs ns hs hg lam hlam hd (N:ℝ) (Nat.cast_nonneg N) j hj f hf K
    (fun a => by simpa only [Real.norm_eq_abs] using hb a)
  have hlimit : Tendsto (fun m=>
      2*(∫X,(Ann m X-∫Z,Ann m Z ∂mu m)^2 ∂mu m)+
      2*(∫X,(Non m X-∫Z,Non m Z ∂mu m)^2 ∂mu m)) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero,zero_add] using (hAnn.const_mul 2).add (hNon.const_mul 2)
  apply squeeze_zero' (Eventually.of_forall fun _=>integral_nonneg fun _=>sq_nonneg _) ?_ hlimit
  filter_upwards [hAnnMem,hNonMem] with m hAm hNm
  have hA : MemLp (Ann m) 2 (mu m) := hAm
  have hN : MemLp (Non m) 2 (mu m) := hNm
  have hAC := hA.sub (memLp_const (∫Z,Ann m Z ∂mu m))
  have hNC := hN.sub (memLp_const (∫Z,Non m Z ∂mu m))
  have hpoint (X:G.Moduli (gs m) (ns m) (fun _=>0)) :
      Full m X=Par m+Ann m X+Non m X :=
    actual_conditional_factorial_three_term SB W0 (gs m) (ns m) (hs m) N j hj f hf K hK hb X
  have hmean : (∫X,Full m X ∂mu m)=Par m+(∫X,Ann m X ∂mu m)+(∫X,Non m X ∂mu m) := by
    have h1 := integral_add ((integrable_const (Par m)).add (hA.integrable (by norm_num)))
      (hN.integrable (by norm_num))
    have h2 := integral_add (integrable_const (Par m)) (hA.integrable (by norm_num))
    simp only [Pi.add_apply] at h1 h2
    simp_rw [hpoint]
    rw [h1,h2,integral_const]
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  have he : (fun X=> (Full m X-∫Z,Full m Z ∂mu m)^2)=
      (fun X=> ((Ann m X-∫Z,Ann m Z ∂mu m)+(Non m X-∫Z,Non m Z ∂mu m))^2) := by
    funext X
    rw [hpoint,hmean]
    ring
  change (∫X,(Full m X-∫Z,Full m Z ∂mu m)^2 ∂mu m)≤_
  rw [he]
  calc
    _ ≤ ∫X,2*(Ann m X-∫Z,Ann m Z ∂mu m)^2+
        2*(Non m X-∫Z,Non m Z ∂mu m)^2 ∂mu m := by
      apply integral_mono (hAC.add hNC).integrable_sq
        ((hAC.integrable_sq.const_mul 2).add (hNC.integrable_sq.const_mul 2))
      intro X
      change ((Ann m X-∫Z,Ann m Z ∂mu m)+(Non m X-∫Z,Non m Z ∂mu m))^2≤
        2*(Ann m X-∫Z,Ann m Z ∂mu m)^2+2*(Non m X-∫Z,Non m Z ∂mu m)^2
      nlinarith [sq_nonneg ((Ann m X-∫Z,Ann m Z ∂mu m)-(Non m X-∫Z,Non m Z ∂mu m))]
    _ = _ := by
      have hi:=integral_add (hAC.integrable_sq.const_mul 2) (hNC.integrable_sq.const_mul 2)
      simp only [Pi.sub_apply] at hi
      rw [hi,integral_const_mul,integral_const_mul]

end WP.V5.Local.FactorialConcentration
