import Papers.WP.Proof.Spectral.NormalWeakH1.DensityTarget
import Papers.WP.Proof.Spectral.NormalWeakH1.Synthesis

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped Topology
namespace WP.V5.Spectral.NormalWeakH1
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal WP.V5.Spectral.NetLowCount
open WP.V5.Stage1.FermiCollar.ClassicalTargets

abbrev SurfaceL2 (X : ProperPointedMeasured) := Lp ℝ 2 X.measure
abbrev GradientL2 (X : ProperPointedMeasured) := PiLp 2 (fun _ : Fin 2 => SurfaceL2 X)

def gradientLpPair (X : ProperPointedMeasured) (a b : SurfaceL2 X) : GradientL2 X :=
  WithLp.toLp 2 ![a,b]

theorem gradientLpPair_norm_sq (X : ProperPointedMeasured) (a b : SurfaceL2 X) :
    ‖gradientLpPair X a b‖^2=‖a‖^2+‖b‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [gradientLpPair,PiLp.toLp_apply,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem gradientLpPair_continuous (X : ProperPointedMeasured) :
    Continuous (fun p : SurfaceL2 X×SurfaceL2 X => gradientLpPair X p.1 p.2) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => SurfaceL2 X)).symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · simpa using (continuous_fst : Continuous (fun p : SurfaceL2 X×SurfaceL2 X => p.1))
  · simpa using (continuous_snd : Continuous (fun p : SurfaceL2 X×SurfaceL2 X => p.2))

/-- Individual classical density is only used to choose genuine actual
smooth functions and their SAME mass/two-gradient L2 approximants. -/
theorem exists_actual_family_approximants (hDensity : CompactWeakH1DensityTarget)
    {I : Type*} [Fintype I] (X : ProperPointedMeasured) [CompactSpace X] [ConnectedSpace X]
    (G : SmoothRealization X) (f : I→X→ℝ) (dx dy : I→ℕ→Plane→ℝ)
    (hw : ∀ i, HasWeakH1Gradient X G.toConformalRealization (f i) (dx i) (dy i)) :
    ∃ phi : ℕ→I→C(X,ℝ),
      (∀ n i, IsSmoothRealFunction X G.toConformalRealization (phi n i)) ∧
      ∃ hm : ∀ n i, MemLp (phi n i) 2 X.measure,
      ∃ hx : ∀ n i, MemLp
        (weakComponent X G.toConformalRealization (strongChartX X G.toConformalRealization (phi n i))) 2 X.measure,
      ∃ hy : ∀ n i, MemLp
        (weakComponent X G.toConformalRealization (strongChartY X G.toConformalRealization (phi n i))) 2 X.measure,
        (∀ i, Tendsto (fun n => (hm n i).toLp (phi n i)) atTop (𝓝 ((hw i).1.toLp (f i)))) ∧
        ∀ i, Tendsto (fun n => gradientLpPair X
          ((hx n i).toLp (weakComponent X G.toConformalRealization (strongChartX X G.toConformalRealization (phi n i))))
          ((hy n i).toLp (weakComponent X G.toConformalRealization (strongChartY X G.toConformalRealization (phi n i)))))
          atTop (𝓝 (gradientLpPair X
            ((hw i).2.1.toLp (weakComponent X G.toConformalRealization (dx i)))
            ((hw i).2.2.1.toLp (weakComponent X G.toConformalRealization (dy i))))) := by
  choose F hs hm hx hy hM hX hY using fun i => hDensity X G (f i) (dx i) (dy i) (hw i)
  refine ⟨fun n i => F i n, (fun n i => hs i n), (fun n i => hm i n),
    (fun n i => hx i n), (fun n i => hy i n), hM, ?_⟩
  intro i
  exact (gradientLpPair_continuous X).tendsto _ |>.comp ((hX i).prodMk_nhds (hY i))

/-- The actual mass class and tensor-gradient class of a raw weak function. -/
def weakMassColumn (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : X→ℝ) (dx dy : ℕ→Plane→ℝ) (h : HasWeakH1Gradient X G f dx dy) : SurfaceL2 X :=
  h.1.toLp f

def weakGradientColumn (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : X→ℝ) (dx dy : ℕ→Plane→ℝ) (h : HasWeakH1Gradient X G f dx dy) : GradientL2 X :=
  gradientLpPair X (h.2.1.toLp (weakComponent X G dx)) (h.2.2.1.toLp (weakComponent X G dy))

def smoothGradientColumn (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : C(X,ℝ))
    (hx : MemLp (weakComponent X G (strongChartX X G f)) 2 X.measure)
    (hy : MemLp (weakComponent X G (strongChartY X G f)) 2 X.measure) : GradientL2 X :=
  gradientLpPair X (hx.toLp (weakComponent X G (strongChartX X G f)))
    (hy.toLp (weakComponent X G (strongChartY X G f)))

/-- The smoothing theorem now controls one ACTUAL family index before ALL
coefficient vectors. Injection and the doubled Rayleigh estimate are OWN
conclusions, not fields of the individual density input. -/
theorem actual_finite_family_eventually_rayleigh (hDensity : CompactWeakH1DensityTarget)
    {I : Type*} [Fintype I] (X : ProperPointedMeasured) [CompactSpace X] [ConnectedSpace X]
    (G : SmoothRealization X) (f : I→X→ℝ) (dx dy : I→ℕ→Plane→ℝ)
    (hw : ∀ i, HasWeakH1Gradient X G.toConformalRealization (f i) (dx i) (dy i))
    (hOrth : Orthonormal ℝ (fun i => weakMassColumn X G.toConformalRealization (f i) (dx i) (dy i) (hw i)))
    (s : ℝ) (hs : 0 < s)
    (hlow : ∀ c : EuclideanSpace ℝ I,
      ‖finiteSynthesis (fun i=>weakGradientColumn X G.toConformalRealization (f i) (dx i) (dy i) (hw i)) c‖^2 ≤
        s*‖finiteSynthesis (fun i=>weakMassColumn X G.toConformalRealization (f i) (dx i) (dy i) (hw i)) c‖^2) :
    ∃ phi : ℕ→I→C(X,ℝ),
      (∀ n i, IsSmoothRealFunction X G.toConformalRealization (phi n i)) ∧
      ∃ hm : ∀ n i, MemLp (phi n i) 2 X.measure,
      ∃ hx : ∀ n i, MemLp
        (weakComponent X G.toConformalRealization (strongChartX X G.toConformalRealization (phi n i))) 2 X.measure,
      ∃ hy : ∀ n i, MemLp
        (weakComponent X G.toConformalRealization (strongChartY X G.toConformalRealization (phi n i))) 2 X.measure,
        ∀ᶠ n in atTop, Function.Injective (finiteSynthesis (fun i=>(hm n i).toLp (phi n i))) ∧
          ∀ c : EuclideanSpace ℝ I,
            ‖finiteSynthesis (fun i=>smoothGradientColumn X G.toConformalRealization (phi n i) (hx n i) (hy n i)) c‖^2 ≤
              (2*s)*‖finiteSynthesis (fun i=>(hm n i).toLp (phi n i)) c‖^2 := by
  obtain ⟨phi,hsm,hm,hx,hy,hV,hE⟩ := exists_actual_family_approximants hDensity X G f dx dy hw
  refine ⟨phi,hsm,hm,hx,hy,?_⟩
  exact finite_columns_eventually_rayleigh
    (fun i=>weakMassColumn X G.toConformalRealization (f i) (dx i) (dy i) (hw i))
    (fun i=>weakGradientColumn X G.toConformalRealization (f i) (dx i) (dy i) (hw i))
    hOrth (fun n i=>(hm n i).toLp (phi n i))
    (fun n i=>smoothGradientColumn X G.toConformalRealization (phi n i) (hx n i) (hy n i))
    hV hE s hs hlow

end WP.V5.Spectral.NormalWeakH1
