import Papers.WP.Proof.Geometry.ActualFixedPositiveSimpleL1.Ratios
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.NestedLaw

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Topology ENNReal
universe u v w z
namespace WP.V5.PositiveFixedSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) {g n r : ℕ} {k : Fin r→ℕ}

include MI in
theorem nested_probability_lintegral (hg : 1≤g) (hn3 : 3≤n)
    (k : Fin r→ℕ) (F : (Fin r→ℝ)→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻X,generalPlanarRemainderWindowSum T g n r k F X ∂wpProbability G g n)=
      (G.wpMeasure g n (fun _=>0) univ)⁻¹ *
      ∑'o : GeneralPlanarRemainderOrbit T g n r k,T.coefficient o.val.val *
        ∫⁻x : Fin r→ℝ in {x|∀i,0≤x i},
          F x*ENNReal.ofReal ((T.cut o.val.val).volumeProduct G x)*∏i,ENNReal.ofReal (x i) := by
  rw [wpProbability,lintegral_smul_measure]
  congr 1
  change (∫⁻X,∑'o : GeneralPlanarRemainderOrbit T g n r k,T.orbitSum o.val.val F X
    ∂G.wpMeasure g n (fun _=>0))=_
  exact (lintegral_tsum (fun o : GeneralPlanarRemainderOrbit T g n r k =>
    (MI.orbitSum_measurable o.val.val F hF).aemeasurable)).trans (tsum_congr (fun o=>
      MI.orbit_integral o.val.val (by unfold WP.Stable;omega)
        (by intro h;have h' := congrArg Prod.snd h;omega)
        (by intro h;have h' := congrArg Prod.snd h;omega) F hF))

lemma nested_fiber_upper (hg : 1≤g) (hn : (∑i,k i)<n)
    (a d : ℕ) (ha : a≤∑i,k i) (I : Fin r→Set ℝ)
    (L : ℝ) (hL : 0≤L) (hsub : ∀i,I i⊆Icc 0 L) :
    (∑o∈Finset.univ.filter (fun o : GeneralPlanarRemainderOrbit T g n r k=>
      generalPlanarOrbitCusps T (by omega : 1≤g) o.val=a ∧
        generalPlanarOrbitDegree T (by omega : 1≤g) o.val=d),generalPlanarRemainderMomentTerm T o I)≤
      ((r+1)^(2*r+(∑i,k i)) : ℕ)*
        (Real.exp ((r:ℝ)*L)*(generalPlanarZeroVolumeCap P ((∑i,k i)+2*r))^r)*
        (if r+d≤a then (n:ℝ)^a*volumeModel P g (n-a+d)/volumeModel P g n*(L^2/2)^r else 0) := by
  classical
  by_cases hgood : r+d≤a
  · rw [ite_eq_left hgood]
    let B : ℝ := Real.exp ((r:ℝ)*L)*(generalPlanarZeroVolumeCap P ((∑i,k i)+2*r))^r*
      (volumeModel P g (n-a+d)/volumeModel P g n)*(L^2/2)^r
    have hV := (diagonal_volume_pos_nonempty P g (n-a+d) (by omega) (by unfold Stable;omega)).le
    have hVp := (diagonal_volume_pos_nonempty P g n (by omega) (by unfold Stable;omega)).le
    have hQ := (generalPlanarZeroVolumeCap_pos P ((∑i,k i)+2*r)).le
    have hB : 0≤B := by dsimp [B];positivity
    have hterm : (∑o∈Finset.univ.filter (fun o : GeneralPlanarRemainderOrbit T g n r k=>
        generalPlanarOrbitCusps T (by omega : 1≤g) o.val=a ∧
          generalPlanarOrbitDegree T (by omega : 1≤g) o.val=d),generalPlanarRemainderMomentTerm T o I)≤
        (Finset.univ.filter (fun o : GeneralPlanarRemainderOrbit T g n r k=>
          generalPlanarOrbitCusps T (by omega : 1≤g) o.val=a ∧
            generalPlanarOrbitDegree T (by omega : 1≤g) o.val=d)).card*B := by
      calc
        _≤∑_o∈Finset.univ.filter (fun o : GeneralPlanarRemainderOrbit T g n r k=>
          generalPlanarOrbitCusps T (by omega : 1≤g) o.val=a ∧
            generalPlanarOrbitDegree T (by omega : 1≤g) o.val=d),B := by
          apply Finset.sum_le_sum
          intro o ho
          obtain ⟨hca,hde⟩ := (Finset.mem_filter.mp ho).2
          have hu := generalPlanarRemainderMomentTerm_upper T (by omega) hn o I L hL hsub
          simpa only [hca,hde,B] using hu
        _=_ := by simp [nsmul_eq_mul]
    have hc : ((Finset.univ.filter (fun o : GeneralPlanarRemainderOrbit T g n r k=>
      generalPlanarOrbitCusps T (by omega : 1≤g) o.val=a ∧
        generalPlanarOrbitDegree T (by omega : 1≤g) o.val=d)).card:ℝ)≤
          ((r+1)^(2*r+(∑i,k i)):ℕ)*(n:ℝ)^a := by
      exact_mod_cast generalPlanarRemainder_fiber_card_uniform T (n:=n) (k:=k) (by omega) a d ha
    exact hterm.trans ((mul_le_mul_of_nonneg_right hc hB).trans_eq (by dsimp [B];ring))
  · rw [generalPlanarRemainder_fiber_empty T (by omega) a d hgood,Finset.sum_empty,ite_eq_right hgood]
    simp


include MI in
theorem nested_all_lengths_mean_positive (hg : 1 ≤ g) (hn3 : 3≤n) (hn : (∑ i, k i) < n)
    (I : Fin r → Set ℝ) (hI : ∀ i, MeasurableSet (I i)) (L : ℝ)
    (hL : 0 ≤ L) (hsub : ∀ i, I i ⊆ Icc 0 L) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      (generalPlanarRemainderWindowSum T g n r k (pantsWindowTest I) X).toReal)
        (wpProbability G g n) ∧
    (∫X : G.Moduli g n (fun _ => 0),
      (generalPlanarRemainderWindowSum T g n r k (pantsWindowTest I) X).toReal
        ∂wpProbability G g n) ≤ generalPlanarRemainderNumericalBound P g n r (∑ i, k i) L := by
  have hs : WP.Stable g n := by unfold WP.Stable;omega
  have hV : 0 < volumeModel P g n := diagonal_volume_pos_nonempty P g n (by omega) hs
  have hmass : G.wpMeasure g n (fun _ => 0) univ = ENNReal.ofReal (volumeModel P g n) := by
    rw [←WP.Geometry.cuspVolume_eq_volumeModel P G g n hs]
    exact (ENNReal.ofReal_toReal (G.finite_volume g n _ hs (fun _ => le_rfl))).symm
  have hterms : ∀o : GeneralPlanarRemainderOrbit T g n r k,
      T.coefficient o.val.val * generalPlanarCutWindowIntegral (G:=G) (T.cut o.val.val) I ≠ ⊤ := by
    intro o
    exact ENNReal.mul_ne_top
      (ne_top_of_le_ne_top (by simp) (multicurve_coefficient_le_one T o.val.val))
      (generalPlanarRemainder_cut_integral_ne_top T (by omega) hn o I L hL hsub)
  have hEq := nested_probability_lintegral T MI hg hn3
    k (pantsWindowTest I) (pantsWindowTest_measurable I hI)
  have hNN : (∫⁻X : G.Moduli g n (fun _ => 0),
      generalPlanarRemainderWindowSum T g n r k (pantsWindowTest I) X
        ∂wpProbability G g n) ≠ ⊤ := by
    rw [hEq,tsum_fintype]
    apply ENNReal.mul_ne_top
    · rw [hmass]
      exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hV).ne'
    · exact ENNReal.sum_ne_top.mpr (fun o _ => hterms o)
  have hm := generalPlanarRemainderWindowSum_measurable H T MI (g:=g) (n:=n) k I hI
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hNN,?_⟩
  have hreal : (∫X : G.Moduli g n (fun _ => 0),
      (generalPlanarRemainderWindowSum T g n r k (pantsWindowTest I) X).toReal
        ∂wpProbability G g n) =
      ∑o : GeneralPlanarRemainderOrbit T g n r k,generalPlanarRemainderMomentTerm T o I := by
    rw [integral_toReal hm.aemeasurable (ae_lt_top hm hNN),hEq,hmass,
      ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal hV.le,tsum_fintype]
    change (volumeModel P g n)⁻¹ *
      (∑ o : GeneralPlanarRemainderOrbit T g n r k,
        T.coefficient o.val.val *
          generalPlanarCutWindowIntegral (G:=G) (T.cut o.val.val) I).toReal = _
    rw [ENNReal.toReal_sum (fun o _ => hterms o),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    rw [ENNReal.toReal_mul,generalPlanarRemainderMomentTerm]
    ring
  rw [hreal,generalPlanarRemainder_sum_by_budget T (by omega)]
  unfold generalPlanarRemainderNumericalBound
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  exact nested_fiber_upper T hg hn a d
    (Nat.le_of_lt_succ (Finset.mem_range.mp ha)) I L hL hsub


include MI in
/-- Genuine nested configurations are negligible on each fixed length box,
at every fixed positive genus, including genus one. -/
theorem actual_nested_fixed_mean_zero (g : ℕ) (hg : 1≤g)
    (k : Fin r→ℕ) (I : Fin r→Set ℝ) (hI : ∀i,MeasurableSet (I i))
    (L : ℝ) (hL : 0≤L) (hsub : ∀i,I i⊆Icc 0 L) :
    (∀ᶠn in atTop,Integrable (fun X : G.Moduli g n (fun _=>0) =>
      (generalPlanarRemainderWindowSum T g n r k (pantsWindowTest I) X).toReal)
      (wpProbability G g n)) ∧
    Tendsto (fun n : ℕ => (∫X : G.Moduli g n (fun _=>0),
      (generalPlanarRemainderWindowSum T g n r k (pantsWindowTest I) X).toReal
        ∂wpProbability G g n)/(n:ℝ)^r) atTop (𝓝 0) := by
  have hgood : ∀ᶠn : ℕ in atTop,3≤n ∧ (∑i,k i)<n := by
    filter_upwards [eventually_ge_atTop ((∑i,k i)+3)] with n hn
    exact ⟨by omega,by omega⟩
  refine ⟨?_,?_⟩
  · filter_upwards [hgood] with n hn
    exact (nested_all_lengths_mean_positive T MI hg hn.1 hn.2 I hI L hL hsub).1
  · apply squeeze_zero' (Eventually.of_forall (fun n=>
      div_nonneg (integral_nonneg (fun _=>ENNReal.toReal_nonneg)) (by positivity))) ?_
      (nested_numerical_fixed_genus_zero P G g r (∑i,k i) L)
    filter_upwards [hgood] with n hn
    exact div_le_div_of_nonneg_right
      (nested_all_lengths_mean_positive T MI hg hn.1 hn.2 I hI L hL hsub).2 (by positivity)

end WP.V5.PositiveFixedSimple
