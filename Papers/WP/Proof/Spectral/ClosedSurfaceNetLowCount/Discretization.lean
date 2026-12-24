import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.Estimates
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Finset Matrix
open scoped NNReal ENNReal Topology
namespace WP.V5.Spectral.NetLowCount
open WP.V5.CoefficientsVolume.GraphCycleLowCount
variable {M : Type*} [MetricSpace M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] (mu : Measure M) [IsFiniteMeasure mu]

/-- Full support of actual area detects actual continuous functions, not only
an equivalence class of representatives. -/
theorem continuous_sq_integral_eq_zero [mu.IsOpenPosMeasure] (f : C(M,ℝ))
    (hf : (∫ x, (f x)^2 ∂mu)=0) : f=0 := by
  have hfi := continuous_integrable mu (⟨_,f.continuous.pow 2⟩ : C(M,ℝ))
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x)) hfi).mp hf
  have heq := MeasureTheory.Measure.eq_of_ae_eq hae (f.continuous.pow 2) continuous_zero
  ext x
  have hx := congrFun heq x
  simpa only [Pi.zero_apply,sq_eq_zero_iff,ContinuousMap.zero_apply] using hx

/-- The original ball averages, only with their canonical Euclidean norm. -/
def euclideanBallAverages (r : ℝ≥0) (hr : 0<r) :
    letI : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
    C(M,ℝ) →ₗ[ℝ] EuclideanSpace ℝ (netSet (M:=M) r) := by
  let : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
  exact (WithLp.linearEquiv 2 ℝ (netSet (M:=M) r→ℝ)).symm.toLinearMap.comp
    (ballAverages mu r)

/-- The two OWN discretization inequalities force an actual low-Rayleigh
subspace into the SAME connected net graph. No injection or dimension/count
bound is assumed. The unique constant mode is subtracted exactly once. -/
theorem actual_net_low_subspace_bound [ConnectedSpace M] [mu.IsOpenPosMeasure]
    (r : ℝ≥0) (hr : 0<r) (S : Submodule ℝ C(M,ℝ)) [FiniteDimensional ℝ S]
    (e : S→M→ℝ) (s A V a b : ℝ) (hs : 0 ≤ s) (hA : 0 ≤ A) (hV : 0 ≤ V)
    (ha : 0<a) (hB : 0 ≤ b) (D D4 : ℕ)
    (he : ∀ f, Integrable (e f) mu) (he0 : ∀ f x, 0 ≤ e f x)
    (hlow : ∀ f, (∫ x, e f x ∂mu) ≤ s*(∫ x, (f.val x)^2 ∂mu))
    (hsmall : A*(D:ℝ)*s ≤ 1/2)
    (hmass : ∀ c : netSet (M:=M) r, a≤(mu (ball c.val (r:ℝ))).toReal)
    (hvol : ∀ c : netSet (M:=M) r, (mu (ball c.val (r:ℝ))).toReal≤ V)
    (hvar : ∀ f : S, ∀ c : netSet (M:=M) r,
      (∫ x in ball c.val (r:ℝ), (f.val x-ballMean mu r c.val f.val)^2 ∂mu) ≤
        A*(∫ x in ball c.val (r:ℝ), e f x ∂mu))
    (hvar4 : ∀ f : S, ∀ c : netSet (M:=M) r,
      (∫ x in ball c.val (4*(r:ℝ)), (f.val x-ballMean mu (4*r) c.val f.val)^2 ∂mu) ≤
        b*(∫ x in ball c.val (4*(r:ℝ)), e f x ∂mu))
    (hD : letI : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
      ∀ x : M, (univ.filter (fun c : netSet (M:=M) r => dist x c.val < (r:ℝ))).card≤ D)
    (hclose : letI : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
      ∀ c : netSet (M:=M) r,
        (univ.filter (fun d : netSet (M:=M) r => dist c.val d.val < 3*(r:ℝ))).card≤ D)
    (hD4 : letI : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
      ∀ x : M, (univ.filter (fun c : netSet (M:=M) r => dist x c.val < 4*(r:ℝ))).card≤ D4) :
    ((Module.finrank ℝ S-1:ℕ):ℝ) ≤
      2*(Nat.card (netSet (M:=M) r):ℝ)*Real.sqrt ((4*b*D*D4*V/a)*s) := by
  classical
  let : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
  let : DecidableEq (netSet (M:=M) r) := Classical.decEq _
  let : DecidableRel (netGraph (M:=M) r).Adj := Classical.decRel _
  let P := (euclideanBallAverages mu r hr).comp S.subtype
  let mass (f : S) := ∫ x, (f.val x)^2 ∂mu
  let energy (f : S) := ∫ x, e f x ∂mu
  let H := 2*b*(D:ℝ)*D4/a
  have hH : 0 ≤ H := by dsimp [H];positivity
  have hmass0 (f : S) : 0 ≤ mass f := integral_nonneg (fun x => sq_nonneg _)
  have hn (f : S) : mass f ≤ 2*V*‖P f‖^2 := by
    have hh := averaging_norm_estimate mu r hr f.val (e f) (he f) (he0 f) A V hA D
      (fun c => ha.trans_le (hmass c)) hvol (hvar f) hD
    have henergy : A*(D:ℝ)*energy f ≤ (1/2)*mass f := by
      calc
        _ ≤ A*(D:ℝ)*(s*mass f) := mul_le_mul_of_nonneg_left (hlow f) (by positivity)
        _ = (A*(D:ℝ)*s)*mass f := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (hmass0 f)
    have hnorm : ‖P f‖^2=∑ c : netSet (M:=M) r, (ballMean mu r c.val f.val)^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs,sq_abs]
      rfl
    rw [←hnorm] at hh
    change mass f ≤ V*‖P f‖^2+A*(D:ℝ)*energy f at hh
    nlinarith
  have hP : Function.Injective P := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm ?_ bot_le
    intro f hf
    change f=0
    have hp : P f=0 := hf
    have hm : mass f=0 := by have hh := hn f;rw [hp,norm_zero,zero_pow (by norm_num)] at hh;linarith [hmass0 f]
    apply Subtype.ext
    exact continuous_sq_integral_eq_zero mu f.val hm
  have hRay (f : S) :
      inner ℝ (P f) (Matrix.toEuclideanLin ((netGraph r).lapMatrix ℝ) (P f)) ≤
        ((4*b*D*D4*V/a)*s)*‖P f‖^2 := by
    have hg := averaging_graph_energy_estimate mu r hr f.val (e f) (he f) (he0 f)
      a b ha hB D D4 hmass (hvar4 f) hclose hD4
    dsimp only at hg
    rw [real_matrix_energy]
    change dotProduct (ballAverages mu r f.val)
      (((netGraph r).lapMatrix ℝ).mulVec (ballAverages mu r f.val)) ≤ _
    calc
      _ ≤ H*energy f := hg
      _ ≤ H*(s*mass f) := mul_le_mul_of_nonneg_left (hlow f) hH
      _ ≤ H*(s*(2*V*‖P f‖^2)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hn f) hs) hH
      _ = _ := by dsimp [H];ring
  have hout := subspace_positive_dim_actual_vertices (netGraph r) (netGraph_connected r hr)
    P hP ((4*b*D*D4*V/a)*s) (by positivity) hRay
  simpa only [Nat.card_eq_fintype_card] using hout

end WP.V5.Spectral.NetLowCount
