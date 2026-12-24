import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.Geometry

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Finset
open scoped NNReal ENNReal Topology
namespace WP.V5.Spectral.NetLowCount
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal

/-- Uniform area-normalized low-subspace count. ALL net, volume, degree,
overlap and injection suppliers are proved internally. Only the exact
ordinary local-analysis target is still a visible conditional input. -/
theorem normal_low_subspace_area_bound (hLocal : UniformLocalAnalysisTarget)
    (K eps : ℝ) (hK : 0 ≤ K) (heps : 0 < eps) :
    ∃ C s0 : ℝ, 0 < C ∧ 0 < s0 ∧
      ∀ (X : ProperPointedMeasured) [CompactSpace X] [ConnectedSpace X]
        (G : SmoothRealization X),
        (∀ i z, letI := G.charts
          z∈(G.atlas.chart i).target → |localCurvature G.weight i z| ≤ K) →
        (letI := G.charts; ENNReal.ofReal eps < globalInjectivityRadius G.weight) →
        ∀ (S : Submodule ℝ C(X,ℝ)) [FiniteDimensional ℝ S],
          (∀ f : S, IsSmoothRealFunction X G.toConformalRealization f.val) →
          ∀ s∈Ioc (0:ℝ) s0,
            (∀ f : S,
              (∫ x, gradientPairDensity X G.toConformalRealization f.val f.val x ∂X.measure) ≤
                s*(∫ x, (f.val x)^2 ∂X.measure)) →
            ((Module.finrank ℝ S-1:ℕ):ℝ) ≤ C*(X.measure univ).toReal*Real.sqrt s := by
  classical
  obtain ⟨r,a,V,A,B,D,hr,ha,hV,hA,hB,h⟩ := normal_local_constants hLocal K eps hK heps
  let U := 4*B*(D:ℝ)*D*V/a
  let T := A*(D:ℝ)
  have hU : 0 ≤ U := by dsimp [U];positivity
  have hT : 0 ≤ T := by dsimp [T];positivity
  have hden : 0 < 2*(T+1) := by positivity
  refine ⟨2/a*Real.sqrt U+1, (2*(T+1))⁻¹, by positivity, by positivity, ?_⟩
  intro X _ _ G hcurv hinj S _ hS s hs hlow
  obtain ⟨hopen,hmass,hvol,hcard,hMult,hf⟩ := h X G hcurv hinj
  let : X.measure.IsOpenPosMeasure := hopen
  let : Fintype (netSet (M:=X) r) := (netSet_finite r hr).fintype
  have hcounts (R : ℝ) (hR : R ≤ 4*(r:ℝ)) (p : X) :
      (univ.filter (fun c : netSet (M:=X) r => dist p c.val < R)).card ≤ D := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using hMult R hR p
  have hsmall : A*(D:ℝ)*s ≤ 1/2 := by
    have hsden : s*(2*(T+1)) ≤ 1 := by
      apply (le_div_iff₀ hden).mp
      simpa only [one_div] using hs.2
    change T*s ≤ 1/2
    nlinarith [hs.1]
  have hdim := actual_net_low_subspace_bound X.measure r hr S
    (fun f x => gradientPairDensity X G.toConformalRealization f.val f.val x)
    s A V a B hs.1.le hA.le hV.le ha hB.le D D
    (fun f => (hf f.val (hS f)).1)
    (fun f x => gradientPairDensity_self_nonneg X G.toConformalRealization f.val x)
    hlow hsmall (fun c => hmass c.val) (fun c => hvol c.val)
    (fun f c => (hf f.val (hS f)).2.1 c.val)
    (fun f c => (hf f.val (hS f)).2.2 c.val)
    (fun x => hcounts (r:ℝ) (by have hh : (0:ℝ) < r := hr;linarith) x)
    (fun c => hcounts (3*(r:ℝ)) (by have hh : (0:ℝ) < r := hr;linarith) c.val)
    (fun x => hcounts (4*(r:ℝ)) le_rfl x)
  change ((Module.finrank ℝ S-1:ℕ):ℝ) ≤ 2*(Nat.card (netSet (M:=X) r):ℝ)*Real.sqrt (U*s) at hdim
  calc
    _ ≤ 2*(Nat.card (netSet (M:=X) r):ℝ)*Real.sqrt (U*s) := hdim
    _ ≤ 2*((X.measure univ).toReal/a)*Real.sqrt (U*s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) (Real.sqrt_nonneg _)
    _ = (2/a*Real.sqrt U)*(X.measure univ).toReal*Real.sqrt s := by
      rw [Real.sqrt_mul hU]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : 2/a*Real.sqrt U ≤ 2/a*Real.sqrt U+1)
        ENNReal.toReal_nonneg) (Real.sqrt_nonneg s)

end WP.V5.Spectral.NetLowCount
