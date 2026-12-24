import Papers.WP.Proof.Local.ActualFiniteDensityMean.Total
import Papers.WP.Proof.Local.SpatialFactorialInversion.SourceLaws
import Papers.WP.Proof.Local.PrimitiveRecovery.WindowMean

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
universe v w z
open Set MeasureTheory Filter
open scoped Topology UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Local.FiniteDensityLaw
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.SurfaceRooting WP.V5.Local.PrimitiveRecovery WP.V5.Local.SpatialInversion
open WP.V5.RawFibre

/-- Scalar extension outside the paper's test domain. This is not a probability law
or a measurable choice of a random object. Every actual invocation has a Borel bounded test. -/
def extendBorelMean {R : ℝ} {j : ℕ} (L : BorelWindowTest R j→ℝ)
    (f : WindowTuple R j→ℝ) : ℝ :=
  if hf : Measurable f ∧ ∃C : ℝ,0≤C ∧ ∀a,|f a|≤C then L ⟨f,hf⟩ else 0

@[simp] theorem extendBorelMean_apply {R : ℝ} {j : ℕ} (L : BorelWindowTest R j→ℝ)
    (f : BorelWindowTest R j) : extendBorelMean L f.val=L f := by
  unfold extendBorelMean
  rw [dite_eq_left f.property]

/-- The common actual mean at integer windows. Order zero is supplied by the
existing factorial identity; this scalar extension at zero is never used in hF. -/
def positiveWindowReference
    (L : ∀(_lam R : ℝ)(_hR : 0≤R)(j : ℕ)(_hj : 0<j),BorelWindowTest R j→ℝ)
    (lam : ℝ) (N j : ℕ) (f : WindowTuple (N:ℝ) j→ℝ) : ℝ :=
  if hj : 0<j then extendBorelMean (L lam (N:ℝ) (Nat.cast_nonneg N) j hj) f else 0

@[simp] theorem positiveWindowReference_apply
    (L : ∀(_lam R : ℝ)(_hR : 0≤R)(j : ℕ)(_hj : 0<j),BorelWindowTest R j→ℝ)
    (lam : ℝ) (N j : ℕ) (hj : 0<j) (f : BorelWindowTest (N:ℝ) j) :
    positiveWindowReference L lam N j f.val=L lam (N:ℝ) (Nat.cast_nonneg N) j hj f := by
  simp [positiveWindowReference,hj]

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}

/-- A genuine common reference is CONSTRUCTED from the already proved full source mean,
before every approximating sequence. No mean/limit/Cauchy field is supplied. -/
theorem exists_common_actual_window_reference (SB : SourceBundle A hc)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0) (lam : ℝ) (hlam : 0<lam) :
    ∃L : (N j : ℕ)→(WindowTuple (N:ℝ) j→ℝ)→ℝ,
      ∀(T : MulticurveTopology.{0,v,w,z} G H)(_MI : MirzakhaniIntegration G H T)
      (gs ns : ℕ→ℕ)(hs : ∀k,WP.Stable (gs k) (ns k)),Tendsto gs atTop atTop→
      Tendsto (fun k=>(ns k:ℝ)/(gs k:ℝ)) atTop (𝓝 lam)→
      ∀N : ℕ,0<N→∀j : ℕ,1≤j→∀eps : ℝ,0<eps→∃K : ℕ,∀k : ℕ,K≤k→
      ∀f : WindowTuple (N:ℝ) j→ℝ,Measurable f→(∀a,‖f a‖≤1)→
      |(∫a,extendWindowTest f a ∂expectedFactorialMeasure
        ((surfaceRootedWPLaw SB (gs k) (ns k) (hs k)).map
          (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)-L N j f|<eps := by
  obtain ⟨L,hL⟩:=WP.V5.FiniteMean.exists_actual_source_mean_finite_density SB W0 S
  refine ⟨positiveWindowReference L lam,?_⟩
  intro T MI gs ns hs hg hd N hN j hj eps heps
  have hjpos : 0<j:=by omega
  obtain ⟨K,hK⟩:=hL T MI gs ns hs hg lam hlam hd (N:ℝ) (Nat.cast_nonneg N) j hjpos
    (eps/2) (by positivity)
  refine ⟨K,?_⟩
  intro k hk f hf hbound
  let F : BorelWindowTest (N:ℝ) j:=⟨f,hf,1,by norm_num,
    fun a=>by simpa only [Real.norm_eq_abs] using hbound a⟩
  have htest : ∀a,|F.val a|≤1:=by intro a;simpa only [Real.norm_eq_abs] using hbound a
  have hh:=hK k hk F htest
  have href:=positiveWindowReference_apply L lam N j hjpos F
  change positiveWindowReference L lam N j f=L lam (N:ℝ) (Nat.cast_nonneg N) j hjpos F at href
  rw [href,source_expected_factorial_eq_prelimit]
  exact hh.trans_lt (by linarith)

end WP.V5.Local.FiniteDensityLaw
