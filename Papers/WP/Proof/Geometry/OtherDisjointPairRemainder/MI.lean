import Papers.WP.Proof.Geometry.OtherDisjointPairRemainder.Catalog
import Papers.WP.Proof.RandomGeometry.GeneralPlanarCutIntegralBound

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators ENNReal Topology
universe uu vv ww zz
namespace WP.V5.Stage1.OtherDisjointPairs
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.SimplePairs
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{uu,vv} P}
  (H : HyperbolicCurveGeometry.{uu,vv,ww} G) (T : MulticurveTopology.{uu,vv,ww,zz} G H)
  (MI : MirzakhaniIntegration G H T) {g n : ℕ}

def countWindow (X : G.Moduli g n (fun _ => 0)) (L : ℝ) : ℝ≥0∞ :=
  ∑o : Orbit T g n,T.orbitSum o.val (pantsWindowTest (fun _ => Icc 0 L)) X

lemma countWindow_eq_count (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    countWindow H T X L=(count H T X L : ℝ≥0∞) := by
  rw [←count_NN H T X L,weightedSum_eq_orbitSum]
  unfold countWindow
  apply Finset.sum_congr rfl
  intro o _
  apply tsum_congr
  intro gamma
  have he : (∀i,H.length (gamma.val i)∈Icc 0 L) ↔ ∀i,H.length (gamma.val i)≤L := by
    constructor
    · intro h i;exact (h i).2
    · intro h i;exact ⟨(H.length_pos _).le,h i⟩
  simp only [pantsWindowTest,pairLengthTest,he]

include MI in
lemma countWindow_measurable (L : ℝ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => countWindow H T X L) :=
  Finset.measurable_sum _ (fun o _ => MI.orbitSum_measurable o.val _
    (pantsWindowTest_measurable _ (fun _ => measurableSet_Icc)))

/-- Finite lower-integral superadditivity suffices for an upper bound;
no unproved joint measurability of the raw WP slice measures is needed. -/
lemma sum_lintegral_le {alpha beta : Type*} [MeasurableSpace alpha]
    (mu : Measure alpha) (s : Finset beta) (f : beta→alpha→ℝ≥0∞) :
    (∑b∈s,∫⁻a,f b a ∂mu)≤∫⁻a,∑b∈s,f b a ∂mu := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add (f b) (fun a => ∑b∈s,f b a))

include MI in
/-- Actual all-remaining ordered2edge MI, using its ORIGINAL orbifold
coefficient≤1 and both physical length Jacobians. The only bound premise
here is the true physical volume sum, independently produced in Sum. -/
lemma wp_lintegral_upper (hg : 3≤g) (L B : ℝ) (hL : 0≤L) (hB : 0≤B)
    (hvolume : ∀x : Fin 2→ℝ,(∀i,x i∈Icc (0 : ℝ) L) →
      (∑o : Orbit T g n,(T.cut o.val).volumeProduct G x)≤B) :
    (∫⁻X : G.Moduli g n (fun _ => 0),countWindow H T X L
      ∂G.wpMeasure g n (fun _ => 0))≤ENNReal.ofReal (B*(L^2/2)^2) := by
  let f : Orbit T g n→(Fin 2→ℝ)→ℝ≥0∞ := fun o x =>
    pantsWindowTest (fun _ => Icc 0 L) x*ENNReal.ofReal ((T.cut o.val).volumeProduct G x)*
      ∏i,ENNReal.ofReal (x i)
  simp only [countWindow]
  rw [lintegral_finsetSum _ (fun o _ => MI.orbitSum_measurable o.val _
    (pantsWindowTest_measurable _ (fun _ => measurableSet_Icc)))]
  calc
    _ ≤ ∑o : Orbit T g n,∫⁻x : Fin 2→ℝ in {x | ∀i,0≤x i},f o x := by
      apply Finset.sum_le_sum
      intro o _
      rw [MI.orbit_integral o.val (by unfold Stable;omega)
        (by intro he;cases Prod.mk.inj he;omega) (by intro he;cases Prod.mk.inj he;omega)
        _ (pantsWindowTest_measurable _ (fun _ => measurableSet_Icc))]
      exact (mul_le_mul' (multicurve_coefficient_le_one T o.val) le_rfl).trans_eq (one_mul _)
    _ ≤ ∫⁻x : Fin 2→ℝ in {x | ∀i,0≤x i},∑o : Orbit T g n,f o x :=
      sum_lintegral_le _ _ f
    _ = ∫⁻x : Fin 2→ℝ in {x | ∀i,0≤x i},
        pantsWindowTest (fun _ => Icc 0 L) x*
          ENNReal.ofReal (∑o : Orbit T g n,(T.cut o.val).volumeProduct G x)*
            ∏i,ENNReal.ofReal (x i) := by
      apply lintegral_congr
      intro x
      rw [ENNReal.ofReal_sum_of_nonneg (fun o _ => volume_nonnegative P G _ x),Finset.mul_sum,Finset.sum_mul]
    _ ≤ _ := physical_window_lintegral_le_const _ (fun _ : Fin 2 => Icc 0 L) L B hL hB
      (fun _ => Subset.rfl) hvolume

include MI in
/-- The same literal probability normalization, with no unordered-pair
factor and no extra one-handle half. -/
lemma probability_lintegral_upper (hg : 3≤g) (hn : 1≤n) (L B : ℝ) (hL : 0≤L) (hB : 0≤B)
    (hvolume : ∀x : Fin 2→ℝ,(∀i,x i∈Icc (0 : ℝ) L) →
      (∑o : Orbit T g n,(T.cut o.val).volumeProduct G x)/cuspVolume G g n≤B) :
    (∫⁻X : G.Moduli g n (fun _ => 0),countWindow H T X L ∂wpProbability G g n)≤
      ENNReal.ofReal (B*(L^2/2)^2) := by
  have hs : Stable g n := by unfold Stable;omega
  have hV : 0<cuspVolume G g n := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hs hn
  have hmass : G.wpMeasure g n (fun _ => 0) univ=ENNReal.ofReal (cuspVolume G g n) :=
    (ENNReal.ofReal_toReal (G.finite_volume g n _ hs (fun _ => le_rfl))).symm
  have hbound := wp_lintegral_upper H T MI hg L (B*cuspVolume G g n) hL (mul_nonneg hB hV.le)
    (fun x hx => (div_le_iff₀ hV).mp (hvolume x hx))
  rw [wpProbability,lintegral_smul_measure,smul_eq_mul]
  apply (mul_le_mul' (le_refl ((G.wpMeasure g n (fun _ => 0) univ)⁻¹)) hbound).trans_eq
  rw [hmass,←ENNReal.ofReal_inv_of_pos hV,←ENNReal.ofReal_mul (inv_nonneg.mpr hV.le)]
  congr 1
  field_simp

include MI in
/-- COMPLETE actual remaining ordered-simple-pair NN count has O(g)
first mean at positive density, now derived from literal graph/volume
allocation estimates and the original length-only MI theorem. -/
theorem count_lintegral_linear_bound (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0≤L) :
    ∃C : ℝ,0<C ∧ ∀ᶠj in atTop,
      (∫⁻X : G.Moduli (gs j) (ns j) (fun _ => 0),countWindow H T X L
        ∂wpProbability G (gs j) (ns j))≤ENNReal.ofReal (C*(gs j : ℝ)) := by
  obtain ⟨C,hC,hb⟩ := total_volume_linear_bound T gs ns hg lam hlam hd L hL
  have hn := WP.V5.Stage1.LeadingLimit.cusps_tendsto_of_positive_density gs ns hg lam hlam hd
  refine ⟨C*(L^2/2)^2+1,by positivity,?_⟩
  filter_upwards [hg.eventually_ge_atTop 3,hn.eventually_ge_atTop 1,hb] with j hgj hnj hj
  have hi := probability_lintegral_upper H T MI hgj hnj L (C*(gs j : ℝ)) hL (by positivity) hj
  refine hi.trans (ENNReal.ofReal_le_ofReal ?_)
  have hgn : 0≤(gs j : ℝ) := Nat.cast_nonneg _
  nlinarith

end WP.V5.Stage1.OtherDisjointPairs
