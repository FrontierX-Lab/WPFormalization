import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.Discretization
import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.NormalAnalysis
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Finset
open scoped NNReal ENNReal Topology
namespace WP.V5.Spectral.NetLowCount
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal

/-- Ordinary local noncollapse gives actual full support. -/
theorem area_openPos_of_small_balls {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (mu : Measure M) (R v : ℝ) (hR : 0 <  R) (hv : 0 <  v)
    (hballs : ∀ (a : ℝ≥0), 0 <  a → (a:ℝ) ≤  R → ∀ p : M,
      ENNReal.ofReal (v*(a:ℝ)^2) ≤  mu (ball p (a:ℝ))) : mu.IsOpenPosMeasure := by
  constructor
  intro U hU hne
  obtain ⟨p,hp⟩ := hne
  obtain ⟨eps,heps,hsub⟩ := Metric.isOpen_iff.mp hU p hp
  let a : ℝ≥0 := ⟨min eps R/2,by positivity⟩
  have ha : 0 <  a := by change 0 < min eps R/2;positivity
  have haR : (a:ℝ) ≤  R := by change min eps R/2 ≤ R;have hh := min_le_right eps R;linarith
  have hae : (a:ℝ) ≤  eps := by change min eps R/2 ≤ eps;have hh := min_le_left eps R;linarith
  have hpos : 0 <  ENNReal.ofReal (v*(a:ℝ)^2) := by positivity
  exact ne_of_gt (hpos.trans_le ((hballs a ha haR p).trans
    (measure_mono ((ball_subset_ball hae).trans hsub))))

/-- All actual overlap and vertex constants are extracted from the ordinary
SAME metric-ball bounds; no degree/overlap/count field is added. -/
theorem normal_local_constants (hLocal : UniformLocalAnalysisTarget)
    (K eps : ℝ) (hK : 0 ≤  K) (heps : 0 <  eps) :
    ∃ r : ℝ≥0, ∃ a V A B : ℝ, ∃ D : ℕ,
      0 <  r ∧ 0 <  a ∧ 0 <  V ∧ 0 <  A ∧ 0 <  B ∧
      ∀ (X : ProperPointedMeasured) [CompactSpace X] [ConnectedSpace X]
        (G : SmoothRealization X),
        (∀ i z, letI := G.charts
          z∈(G.atlas.chart i).target → |localCurvature G.weight i z| ≤  K) →
        (letI := G.charts; ENNReal.ofReal eps <  globalInjectivityRadius G.weight) →
        X.measure.IsOpenPosMeasure ∧
        (∀ c : X, a ≤ (X.measure (ball c (r:ℝ))).toReal) ∧
        (∀ c : X, (X.measure (ball c (r:ℝ))).toReal ≤  V) ∧
        (Nat.card (netSet (M:=X) r):ℝ) ≤ (X.measure univ).toReal/a ∧
        (∀ R : ℝ, R ≤ 4*(r:ℝ) → ∀ p : X,
          Nat.card {c : netSet (M:=X) r // dist p c.val <  R} ≤  D) ∧
        ∀ f : C(X,ℝ), IsSmoothRealFunction X G.toConformalRealization f →
          Integrable (gradientPairDensity X G.toConformalRealization f f) X.measure ∧
          (∀ p : X, (∫ x in ball p (r:ℝ), (f x-ballMean X.measure r p f)^2 ∂X.measure)  ≤ 
            A*(∫ x in ball p (r:ℝ), gradientPairDensity X G.toConformalRealization f f x ∂X.measure)) ∧
          (∀ p : X, (∫ x in ball p (4*(r:ℝ)), (f x-ballMean X.measure (4*r) p f)^2 ∂X.measure)  ≤ 
            B*(∫ x in ball p (4*(r:ℝ)), gradientPairDensity X G.toConformalRealization f f x ∂X.measure)) := by
  classical
  obtain ⟨r,v,V,A,hr,hv,hV,hA,hrE,h⟩ := hLocal K eps hK heps
  let a := v*((r:ℝ)/4)^2
  let b := V*(5*(r:ℝ))^2
  let D : ℕ := ⌈b/a⌉₊
  have ha : 0 < a := by dsimp [a];positivity
  have hb : 0 <  b := by dsimp [b];positivity
  refine ⟨r,a,V*(r:ℝ)^2,A*(r:ℝ)^2,A*(4*(r:ℝ))^2,D,
    hr,ha,by positivity,by positivity,by positivity,?_⟩
  intro X _ _ G hcurv hinj
  have hl := h X G hcurv hinj
  have hr0 : (0:ℝ) <  r := hr
  have hsmall : ∀ x : X, ENNReal.ofReal a ≤  X.measure (ball x ((r:ℝ)/4)) := by
    intro x
    simpa only [a,NNReal.coe_div,NNReal.coe_ofNat] using
      (hl (r/4) (by positivity) (by nlinarith) x).1
  have hopen : X.measure.IsOpenPosMeasure := by
    apply area_openPos_of_small_balls X.measure (5*(r:ℝ)) v (by positivity) hv
    intro t ht htR x
    exact (hl t ht (by exact_mod_cast htR) x).1
  have hmass : ∀ x : X, a ≤ (X.measure (ball x (r:ℝ))).toReal := by
    intro x
    have hh := (hsmall x).trans (measure_mono (ball_subset_ball (by linarith : (r:ℝ)/4 ≤  r)))
    have ht := ENNReal.toReal_mono (measure_ne_top _ _) hh
    simpa only [ENNReal.toReal_ofReal ha.le] using ht
  have hvol : ∀ x : X, (X.measure (ball x (r:ℝ))).toReal ≤  V*(r:ℝ)^2 := by
    intro x
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hl r hr (by nlinarith) x).2.1
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤  V*(r:ℝ)^2)] using ht
  refine ⟨hopen,hmass,hvol,vertex_card_le_area r hr X.measure a ha hsmall,?_,?_⟩
  · let : Fintype (netSet (M:=X) r) := (netSet_finite r hr).fintype
    intro R hR x
    have hhi : ∀ p : X, X.measure (ball p (R+(r:ℝ)/4)) ≤  ENNReal.ofReal b := by
      intro p
      apply (measure_mono (ball_subset_ball (by linarith : R+(r:ℝ)/4 ≤ 5*(r:ℝ)))).trans
      simpa only [b,NNReal.coe_mul,NNReal.coe_ofNat] using
        (hl (5*r) (by positivity) le_rfl p).2.1
    have hc := radius_overlap_bound r hr X.measure R a b ha hb.le hsmall hhi x
    have hceil : ((univ.filter (fun c : netSet (M:=X) r => dist x c.val <  R)).card:ℝ) ≤ D :=
      hc.trans (Nat.le_ceil _)
    have hnat : (univ.filter (fun c : netSet (M:=X) r => dist x c.val <  R)).card ≤ D := by
      exact_mod_cast hceil
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using hnat
  · intro f hf
    have h1 := (hl r hr (by nlinarith) X.root).2.2 f hf
    refine ⟨h1.1,?_,?_⟩
    · intro p
      exact ((hl r hr (by nlinarith) p).2.2 f hf).2
    · intro p
      simpa only [NNReal.coe_mul,NNReal.coe_ofNat] using
        ((hl (4*r) (by positivity) (by nlinarith) p).2.2 f hf).2

end WP.V5.Spectral.NetLowCount
