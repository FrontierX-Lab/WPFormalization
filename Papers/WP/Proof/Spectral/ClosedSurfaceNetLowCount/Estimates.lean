import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.Averages
import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.Variational
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Finset
open scoped NNReal ENNReal Topology
namespace WP.V5.Spectral.NetLowCount
variable {M : Type*} [MetricSpace M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] (mu : Measure M) [IsFiniteMeasure mu]

/- The actual finite overlapping-ball integral estimate, valid for any
integrable nonnegative energy density on the SAME measure. -/
omit [CompactSpace M] [IsFiniteMeasure mu] in
theorem overlap_integral_bound (r : ℝ≥0) (R : ℝ)
    (I : Finset (netSet (M:=M) r)) (D : ℕ)
    (hD : ∀ x : M, (I.filter (fun c : netSet (M:=M) r => dist x c.val < R)).card ≤ D)
    (e : M → ℝ) (he : Integrable e mu) (he0 : ∀ x, 0≤e x) :
    (∑ c∈I, ∫ x in ball c.val R, e x ∂mu) ≤ (D:ℝ)*(∫ x, e x ∂mu) := by
  classical
  have hI (c : netSet (M:=M) r) : Integrable ((ball c.val R).indicator e) mu :=
    he.indicator isOpen_ball.measurableSet
  calc
    _ = ∫ x, ∑ c∈I, (ball c.val R).indicator e x ∂mu := by
      simp_rw [← integral_indicator isOpen_ball.measurableSet]
      exact (integral_finsetSum I (fun c _ => hI c)).symm
    _ ≤ ∫ x, (D:ℝ)*e x ∂mu := by
      apply integral_mono (integrable_finsetSum I (fun c _ => hI c)) (he.const_mul _)
      intro x
      change (∑ c∈I, (ball c.val R).indicator e x) ≤ (D:ℝ)*e x
      have hid : (∑ c∈I, (ball c.val R).indicator e x) =
          ((I.filter (fun c => dist x c.val < R)).card : ℝ)*e x := by
        simp only [Set.indicator_apply,mem_ball,← Finset.sum_filter]
        simp
      rw [hid]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD x) (he0 x)
    _ = _ := integral_const_mul _ _

/- The actual open ball cover bounds the whole mass by the sum of ball
masses, with no unproved cover or observation-map supplier. -/
omit [IsFiniteMeasure mu] in
theorem cover_integral_le_sum (r : ℝ≥0) (hr : 0<r)
    (e : M → ℝ) (he : Integrable e mu) (he0 : ∀ x, 0≤e x) :
    letI : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
    (∫ x, e x ∂mu) ≤ ∑ c : netSet (M:=M) r, ∫ x in ball c.val (r:ℝ), e x ∂mu := by
  classical
  let : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
  have hI (c : netSet (M:=M) r) : Integrable ((ball c.val (r:ℝ)).indicator e) mu :=
    he.indicator isOpen_ball.measurableSet
  calc
    _ ≤ ∫ x, ∑ c : netSet (M:=M) r, (ball c.val (r:ℝ)).indicator e x ∂mu := by
      apply integral_mono he (integrable_finsetSum univ (fun c _ => hI c))
      intro x
      obtain ⟨c,hc⟩ := open_ball_cover r hr x
      have hnn (d : netSet (M:=M) r) (_hd : d∈(univ : Finset (netSet (M:=M) r))) :
          0 ≤ (ball d.val (r:ℝ)).indicator e x := by
        by_cases hx : x∈ball d.val (r:ℝ)
        · simpa [Set.indicator_of_mem hx] using he0 x
        · simp [Set.indicator_of_notMem hx]
      have hh := Finset.single_le_sum hnn (Finset.mem_univ c)
      simpa only [Set.indicator_of_mem hc] using hh
    _ = _ := by
      rw [integral_finsetSum univ (fun c _ => hI c)]
      simp_rw [integral_indicator isOpen_ball.measurableSet]

/- The paper's first discretization estimate, for the original averages.
Only local variance Poincare, actual ball volume and actual overlap enter;
no spectral/result hypothesis is stored in a record. -/
theorem averaging_norm_estimate (r : ℝ≥0) (hr : 0<r) (f : C(M,ℝ))
    (e : M → ℝ) (he : Integrable e mu) (he0 : ∀ x, 0≤e x)
    (A V : ℝ) (hA : 0≤A) (D : ℕ)
    (hmass : ∀ c : netSet (M:=M) r, 0<(mu (ball c.val (r:ℝ))).toReal)
    (hvol : ∀ c : netSet (M:=M) r, (mu (ball c.val (r:ℝ))).toReal ≤ V)
    (hvar : ∀ c : netSet (M:=M) r,
      (∫ x in ball c.val (r:ℝ), (f x-ballMean mu r c.val f)^2 ∂mu) ≤
        A*(∫ x in ball c.val (r:ℝ), e x ∂mu))
    (hD : letI : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
      ∀ x : M, (univ.filter (fun c : netSet (M:=M) r => dist x c.val < (r:ℝ))).card ≤ D) :
    letI : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
    (∫ x, (f x)^2 ∂mu) ≤
      V*(∑ c : netSet (M:=M) r, (ballMean mu r c.val f)^2) +
        A*D*(∫ x, e x ∂mu) := by
  classical
  let : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
  have hf2 : Integrable (fun x => (f x)^2) mu :=
    continuous_integrable mu ⟨_,f.continuous.pow 2⟩
  have hlocal (c : netSet (M:=M) r) :
      (∫ x in ball c.val (r:ℝ), (f x)^2 ∂mu) ≤
        A*(∫ x in ball c.val (r:ℝ), e x ∂mu)+V*(ballMean mu r c.val f)^2 := by
    rw [ball_second_moment_eq mu r c.val f (hmass c)]
    exact add_le_add (hvar c) (mul_le_mul_of_nonneg_right (hvol c) (sq_nonneg _))
  calc
    _ ≤ ∑ c : netSet (M:=M) r, ∫ x in ball c.val (r:ℝ), (f x)^2 ∂mu :=
      cover_integral_le_sum mu r hr _ hf2 (fun _ => sq_nonneg _)
    _ ≤ ∑ c : netSet (M:=M) r,
        (A*(∫ x in ball c.val (r:ℝ), e x ∂mu)+V*(ballMean mu r c.val f)^2) :=
      Finset.sum_le_sum (fun c _ => hlocal c)
    _ = A*(∑ c : netSet (M:=M) r, ∫ x in ball c.val (r:ℝ), e x ∂mu)+
        V*(∑ c : netSet (M:=M) r, (ballMean mu r c.val f)^2) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    _ ≤ A*((D:ℝ)*(∫ x, e x ∂mu))+
        V*(∑ c : netSet (M:=M) r, (ballMean mu r c.val f)^2) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (overlap_integral_bound mu r (r:ℝ) univ D hD e he he0) hA) le_rfl
    _ = _ := by ring

/- The SECOND discretization estimate begins with this actual edge bound.
The two original averaging balls lie in the explicit same larger ball. -/
theorem averaging_edge_energy_bound (r : ℝ≥0) (hr : 0<r) (f : C(M,ℝ))
    (e : M → ℝ) (a B : ℝ) (ha : 0<a)
    (hmass : ∀ c : netSet (M:=M) r, a≤(mu (ball c.val (r:ℝ))).toReal)
    (hvar : ∀ c : netSet (M:=M) r,
      (∫ x in ball c.val (4*(r:ℝ)),
        (f x-ballMean mu (4*r) c.val f)^2 ∂mu) ≤
          B*(∫ x in ball c.val (4*(r:ℝ)), e x ∂mu))
    (c d : netSet (M:=M) r) (hcd : (netGraph r).Adj c d) :
    (ballMean mu r c.val f-ballMean mu r d.val f)^2 ≤
      (4*B/a)*(∫ x in ball c.val (4*(r:ℝ)), e x ∂mu) := by
  let z := ballMean mu (4*r) c.val f
  let J := ∫ x in ball c.val (4*(r:ℝ)), (f x-z)^2 ∂mu
  have hfc : Integrable (fun x => (f x-z)^2) mu :=
    continuous_integrable mu ⟨_,(f.continuous.sub continuous_const).pow 2⟩
  have hcMass : 0<(mu (ball c.val (r:ℝ))).toReal := ha.trans_le (hmass c)
  have hdMass : 0<(mu (ball d.val (r:ℝ))).toReal := ha.trans_le (hmass d)
  have hsubC : ball c.val (r:ℝ) ⊆ ball c.val (4*(r:ℝ)) :=
    ball_subset_ball (by have h : (0:ℝ)<r := hr;linarith)
  have hsubD : ball d.val (r:ℝ) ⊆ ball c.val (4*(r:ℝ)) := by
    intro x hx
    have hh := mem_ball.mp hx
    have hg := hcd.2
    have ht := dist_triangle x d.val c.val
    rw [dist_comm d.val c.val] at ht
    exact mem_ball.mpr (by linarith)
  have hcJ : a*(ballMean mu r c.val f-z)^2≤J := by
    calc
      _ ≤ (mu (ball c.val (r:ℝ))).toReal*(ballMean mu r c.val f-z)^2 :=
        mul_le_mul_of_nonneg_right (hmass c) (sq_nonneg _)
      _ ≤ ∫ x in ball c.val (r:ℝ), (f x-z)^2 ∂mu :=
        ball_mean_deviation_sq_le mu r c.val f hcMass z
      _ ≤ _ := setIntegral_mono_set hfc.integrableOn
        (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ hx => hsubC hx)
  have hdJ : a*(ballMean mu r d.val f-z)^2≤J := by
    calc
      _ ≤ (mu (ball d.val (r:ℝ))).toReal*(ballMean mu r d.val f-z)^2 :=
        mul_le_mul_of_nonneg_right (hmass d) (sq_nonneg _)
      _ ≤ ∫ x in ball d.val (r:ℝ), (f x-z)^2 ∂mu :=
        ball_mean_deviation_sq_le mu r d.val f hdMass z
      _ ≤ _ := setIntegral_mono_set hfc.integrableOn
        (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ hx => hsubD hx)
  have htri : (ballMean mu r c.val f-ballMean mu r d.val f)^2 ≤
      2*(ballMean mu r c.val f-z)^2+2*(ballMean mu r d.val f-z)^2 := by
    nlinarith [sq_nonneg (ballMean mu r c.val f+ballMean mu r d.val f-2*z)]
  have hsum : a*(ballMean mu r c.val f-ballMean mu r d.val f)^2 ≤ 4*J := by
    have hh := mul_le_mul_of_nonneg_left htri ha.le
    nlinarith
  have hv : J ≤ B*(∫ x in ball c.val (4*(r:ℝ)), e x ∂mu) := by
    simpa only [NNReal.coe_mul,NNReal.coe_ofNat] using hvar c
  have hout : (ballMean mu r c.val f-ballMean mu r d.val f)^2 ≤
      (4*B*(∫ x in ball c.val (4*(r:ℝ)), e x ∂mu))/a := by
    apply (le_div_iff₀ ha).mpr
    nlinarith
  convert hout using 1
  ring

/- Full actual graph-energy bound. The finite neighbour and larger-ball
multiplicities are computed subsets of the SAME original net; actual local
volume packing supplies them, not independent result record fields. -/
theorem averaging_graph_energy_estimate (r : ℝ≥0) (hr : 0<r) (f : C(M,ℝ))
    (e : M → ℝ) (he : Integrable e mu) (he0 : ∀ x, 0≤e x)
    (a B : ℝ) (ha : 0<a) (hB : 0≤B) (D D4 : ℕ)
    (hmass : ∀ c : netSet (M:=M) r, a≤(mu (ball c.val (r:ℝ))).toReal)
    (hvar : ∀ c : netSet (M:=M) r,
      (∫ x in ball c.val (4*(r:ℝ)),
        (f x-ballMean mu (4*r) c.val f)^2 ∂mu) ≤
          B*(∫ x in ball c.val (4*(r:ℝ)), e x ∂mu))
    (hclose : letI : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
      ∀ c : netSet (M:=M) r,
        (univ.filter (fun d : netSet (M:=M) r => dist c.val d.val < 3*(r:ℝ))).card ≤ D)
    (hD4 : letI : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
      ∀ x : M, (univ.filter (fun c : netSet (M:=M) r => dist x c.val < 4*(r:ℝ))).card ≤ D4) :
    letI : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
    let : DecidableEq (netSet (M:=M) r) := Classical.decEq _
    let : DecidableRel (netGraph (M:=M) r).Adj := Classical.decRel _
    dotProduct (ballAverages mu r f)
      (Matrix.mulVec ((netGraph r).lapMatrix ℝ) (ballAverages mu r f)) ≤
        (2*B*D*D4/a)*(∫ x, e x ∂mu) := by
  classical
  let : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
  let : DecidableEq (netSet (M:=M) r) := Classical.decEq _
  let : DecidableRel (netGraph (M:=M) r).Adj := Classical.decRel _
  let K := 4*B/a
  let Eball (c : netSet (M:=M) r) := ∫ x in ball c.val (4*(r:ℝ)), e x ∂mu
  have hK : 0≤K := by dsimp [K];positivity
  have hE (c : netSet (M:=M) r) : 0≤Eball c := integral_nonneg he0
  have hrow (c : netSet (M:=M) r) :
      (∑ d : netSet (M:=M) r, if (netGraph r).Adj c d then
        (ballMean mu r c.val f-ballMean mu r d.val f)^2 else 0) ≤ (D:ℝ)*(K*Eball c) := by
    calc
      _ ≤ ∑ d : netSet (M:=M) r,
          if dist c.val d.val < 3*(r:ℝ) then K*Eball c else 0 := by
        apply Finset.sum_le_sum
        intro d _
        by_cases hadj : (netGraph r).Adj c d
        · rw [ite_eq_left hadj,ite_eq_left hadj.2]
          exact averaging_edge_energy_bound mu r hr f e a B ha hmass hvar c d hadj
        · rw [ite_eq_right hadj]
          split_ifs
          · exact mul_nonneg hK (hE c)
          · exact le_rfl
      _ = ((univ.filter (fun d : netSet (M:=M) r => dist c.val d.val < 3*(r:ℝ))).card:ℝ)*
          (K*Eball c) := by rw [←Finset.sum_filter];simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hclose c) (mul_nonneg hK (hE c))
  have henergy := (netGraph r).lapMatrix_toLinearMap₂' ℝ (ballAverages mu r f)
  rw [Matrix.toLinearMap₂'_apply'] at henergy
  dsimp only
  rw [henergy]
  change (∑ c : netSet (M:=M) r, ∑ d : netSet (M:=M) r,
    if (netGraph r).Adj c d then (ballMean mu r c.val f-ballMean mu r d.val f)^2 else 0)/2 ≤ _
  calc
    _ ≤ (∑ c : netSet (M:=M) r, (D:ℝ)*(K*Eball c))/2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun c _ => hrow c)) (by norm_num)
    _ = ((D:ℝ)*K)/2*(∑ c : netSet (M:=M) r, Eball c) := by
      rw [←Finset.mul_sum,←Finset.mul_sum]
      ring
    _ ≤ ((D:ℝ)*K)/2*((D4:ℝ)*(∫ x, e x ∂mu)) := by
      apply mul_le_mul_of_nonneg_left
      · exact overlap_integral_bound mu r (4*(r:ℝ)) univ D4 hD4 e he he0
      · positivity
    _ = _ := by dsimp [K];ring

end WP.V5.Spectral.NetLowCount
