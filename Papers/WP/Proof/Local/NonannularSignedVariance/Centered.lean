import Papers.WP.Proof.Local.NonannularSignedVariance.Parts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w
open Set MeasureTheory Filter
open scoped Classical BigOperators Topology UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.NonannularSigned
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.TupleIntegral WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.FiniteMean WP.V5.Local.FactorialConcentration
open WP.V5.Local.ParabolicMean
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
  {H:HyperbolicCurveGeometry.{0,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}

/-- A paper-OWN intermediate implication on the literal original statistic.
Nonnegative concentration is not an external leaf or a Source field; the
actual nonnegative producer must discharge it in the final consumer. -/
theorem actual_nonannular_signed_variance_of_nonnegative (SB:SourceBundle A hc)
    (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))
    (R:ℝ)(hR:0≤R)(j:ℕ)
    (hNN:∀q:BorelWindowTest R j,(∀a,0≤q.val a)→
      (∀ᶠm:ℕ in atTop,MemLp
        (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>
          originalNonannularStatistic SB (hs m) X R j q.val)
        2 (wpProbability G (gs m) (ns m))) ∧
      Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),
        (originalNonannularStatistic SB (hs m) X R j q.val-
          ∫Z:G.Moduli (gs m) (ns m) (fun _=>0),
            originalNonannularStatistic SB (hs m) Z R j q.val
            ∂wpProbability G (gs m) (ns m))^2
        ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ)))
    (f:BorelWindowTest R j):
    (∀ᶠm:ℕ in atTop,MemLp
      (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>
        originalNonannularStatistic SB (hs m) X R j f.val)
      2 (wpProbability G (gs m) (ns m))) ∧
    Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),
      (originalNonannularStatistic SB (hs m) X R j f.val-
        ∫Z:G.Moduli (gs m) (ns m) (fun _=>0),
          originalNonannularStatistic SB (hs m) Z R j f.val
          ∂wpProbability G (gs m) (ns m))^2
      ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ)) := by
  obtain ⟨hpMem,hpLim⟩:=hNN (positiveTest f) (fun _=>le_max_right _ _)
  obtain ⟨hnMem,hnLim⟩:=hNN (negativeTest f) (fun _=>le_max_right _ _)
  let mu (m:ℕ):=wpProbability G (gs m) (ns m)
  let Pos (m:ℕ):=fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>
    originalNonannularStatistic SB (hs m) X R j (positiveTest f).val
  let Neg (m:ℕ):=fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>
    originalNonannularStatistic SB (hs m) X R j (negativeTest f).val
  let All (m:ℕ):=fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>
    originalNonannularStatistic SB (hs m) X R j f.val
  let (m:ℕ):IsProbabilityMeasure (mu m):=source_wp_probability (G:=G) (gs m) (ns m) (hs m)
  have he (m:ℕ)(X:G.Moduli (gs m) (ns m) (fun _=>0)):
      All m X=Pos m X-Neg m X:=originalNonannularStatistic_parts SB (hs m) X R hR j f
  constructor
  · filter_upwards [hpMem,hnMem] with m hp hn
    have hfun : All m=(fun X=>Pos m X-Neg m X):=funext (he m)
    change MemLp (All m) 2 (mu m)
    rw [hfun]
    exact hp.sub hn
  · have hlimit : Tendsto (fun m=>
        2*(∫X,(Pos m X-∫Z,Pos m Z ∂mu m)^2 ∂mu m)+
        2*(∫X,(Neg m X-∫Z,Neg m Z ∂mu m)^2 ∂mu m)) atTop (𝓝 (0:ℝ)) := by
      simpa only [mul_zero,zero_add] using (hpLim.const_mul 2).add (hnLim.const_mul 2)
    apply squeeze_zero' (Eventually.of_forall fun _=>integral_nonneg fun _=>sq_nonneg _) ?_ hlimit
    filter_upwards [hpMem,hnMem] with m hp hn
    have hP : MemLp (Pos m) 2 (mu m):=hp
    have hN : MemLp (Neg m) 2 (mu m):=hn
    have hPC:=hP.sub (memLp_const (∫Z,Pos m Z ∂mu m))
    have hNC:=hN.sub (memLp_const (∫Z,Neg m Z ∂mu m))
    have hmean : (∫X,All m X ∂mu m)=(∫X,Pos m X ∂mu m)-(∫X,Neg m X ∂mu m) := by
      simp_rw [he m]
      exact integral_sub (hP.integrable (by norm_num)) (hN.integrable (by norm_num))
    have hsquare : (fun X=>(All m X-∫Z,All m Z ∂mu m)^2)=
        (fun X=>((Pos m X-∫Z,Pos m Z ∂mu m)-(Neg m X-∫Z,Neg m Z ∂mu m))^2) := by
      funext X
      rw [he m,hmean]
      ring
    change (∫X,(All m X-∫Z,All m Z ∂mu m)^2 ∂mu m)≤_
    rw [hsquare]
    calc
      _≤∫X,2*(Pos m X-∫Z,Pos m Z ∂mu m)^2+
          2*(Neg m X-∫Z,Neg m Z ∂mu m)^2 ∂mu m := by
        apply integral_mono (hPC.sub hNC).integrable_sq
          ((hPC.integrable_sq.const_mul 2).add (hNC.integrable_sq.const_mul 2))
        intro X
        change ((Pos m X-∫Z,Pos m Z ∂mu m)-(Neg m X-∫Z,Neg m Z ∂mu m))^2≤
          2*(Pos m X-∫Z,Pos m Z ∂mu m)^2+2*(Neg m X-∫Z,Neg m Z ∂mu m)^2
        nlinarith [sq_nonneg ((Pos m X-∫Z,Pos m Z ∂mu m)+(Neg m X-∫Z,Neg m Z ∂mu m))]
      _=_:=by
        have hi:=integral_add (hPC.integrable_sq.const_mul 2) (hNC.integrable_sq.const_mul 2)
        simp only [Pi.sub_apply] at hi
        rw [hi,integral_const_mul,integral_const_mul]

/-- The exact unbundled test format used by the frozen original hV callback.
The bounded-Borel subtype is constructed here from ordinary test data. -/
theorem original_nonannular_raw_test_variance_of_nonnegative (SB:SourceBundle A hc)
    (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))
    (R:ℝ)(hR:0≤R)(j:ℕ)
    (hNN:∀q:BorelWindowTest R j,(∀a,0≤q.val a)→
      (∀ᶠm:ℕ in atTop,MemLp
        (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>
          originalNonannularStatistic SB (hs m) X R j q.val)
        2 (wpProbability G (gs m) (ns m))) ∧
      Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),
        (originalNonannularStatistic SB (hs m) X R j q.val-
          ∫Z:G.Moduli (gs m) (ns m) (fun _=>0),
            originalNonannularStatistic SB (hs m) Z R j q.val
            ∂wpProbability G (gs m) (ns m))^2
        ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ)))
    (f:WindowTuple R j→ℝ)(hf:Measurable f)(K:ℝ)(hK:0≤K)(hb:∀a,‖f a‖≤K):
    (∀ᶠm:ℕ in atTop,MemLp
      (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>
        originalNonannularStatistic SB (hs m) X R j f)
      2 (wpProbability G (gs m) (ns m))) ∧
    Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),
      (originalNonannularStatistic SB (hs m) X R j f-
        ∫Z:G.Moduli (gs m) (ns m) (fun _=>0),
          originalNonannularStatistic SB (hs m) Z R j f
          ∂wpProbability G (gs m) (ns m))^2
      ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ)) := by
  let q:BorelWindowTest R j:=⟨f,hf,K,hK,fun a=>by
    simpa only [Real.norm_eq_abs] using hb a⟩
  exact actual_nonannular_signed_variance_of_nonnegative SB gs ns hs R hR j hNN q

end WP.V5.Local.NonannularSigned
