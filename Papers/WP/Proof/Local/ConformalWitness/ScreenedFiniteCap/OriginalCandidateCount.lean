import Papers.WP.Proof.Local.ActualAnnularSimpleMean.OriginalWaistRates
import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.FixedLengthCapTail

/-! The original large planar vertex is sampled by the genuine one-waist
cut catalogue. The old star is used only to compute its WP mean. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open Set MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1 WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.SinglePlanar
open WP.V5.Stage1.PositivePlanar.Weighted (lengthTest)
open WP.V5.Local.ParabolicMean WP.V5.Local.TupleIntegral WP.V5.RawFibre
open WP.V5.AnnularMean WP.RandomGeometry WP.V5.Local.AnnularBorel
open WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
  {g n : ℕ} (hs : WP.Stable g n)

abbrev planarClass (k : ℕ) (D : MulticurveCutData n 1) : Prop :=
  ∃ labels : Finset (Fin n), D.PlanarSide 0 labels ∧ labels.card = k

private theorem planarClass_invariant (k : ℕ) {D E : MulticurveCutData n 1}
    (e : D.Isomorphism E) : planarClass k D ↔ planarClass k E :=
  exists_congr fun s => and_congr_left' (e.planarSide 0 s)

include MI S in
/-- On the original WP source the true-cut count for a fixed planar cusp type
is integrable, and its mean is bounded by the usual one-waist count of that
type. This uses the old numerical cut catalogue only under the integral. -/
theorem original_planar_class_mean_le (hg : 3 ≤ g) (k : ℕ) (L : ℝ) :
    let U := actualWaistClassSum A hc W0 hs (planarClass k) L (fun _ => (1 : ℝ))
    Integrable U (wpProbability G g n) ∧
      (∫ X, U X ∂wpProbability G g n) ≤
        ∫ X, (H.planarCount X k L : ℝ) ∂wpProbability G g n := by
  classical
  intro U
  let q : ℝ → ℝ := fun _ => 1
  let B (X : G.Moduli g n (fun _ => 0)) := (H.planarCount X k L : ℝ)
  have h11 : (g,n) ≠ (1,1) := fun h => by have := congrArg Prod.fst h; omega
  have h20 : (g,n) ≠ (2,0) := fun h => by have := congrArg Prod.fst h; omega
  have hq : Measurable q := measurable_const
  have hMean := (actualWaistClassSum_nn_mean A hc T MI W0 S hs
    (planarClass k) (planarClass_invariant k) h11 h20 L (fun t => ENNReal.ofReal |q t|)
    (ENNReal.measurable_ofReal.comp hq.abs)).2
  have hEq (X : G.Moduli g n (fun _ => 0)) :
      (∑ o : {o : T.Orbit g n 1 // planarClass k (T.cut o)},
          T.orbitSum o.val (lengthTest L fun t => ENNReal.ofReal |q t|) X) =
        ENNReal.ofReal (B X) := by
    let a : Fin 1 → ℕ := fun _ => k
    let e : {o : T.Orbit g n 1 // planarClass k (T.cut o)} ≃ GeneralPlanarOrbit T g n 1 a :=
      { toFun := fun o => ⟨o.val,fun i => by simpa only [Fin.eq_zero i] using o.property⟩
        invFun := fun o => ⟨o.val,o.property 0⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let F := pantsWindowTest (fun _ : Fin 1 => Icc 0 L)
    have hTests (o : T.Orbit g n 1) :
        T.orbitSum o (lengthTest L fun t => ENNReal.ofReal |q t|) X = T.orbitSum o F X := by
      unfold MulticurveTopology.orbitSum
      apply tsum_congr
      intro γ
      let x (i : Fin 1) := H.length (γ.val i)
      change lengthTest L (fun t => ENNReal.ofReal |q t|) x = F x
      have hPos : 0 ≤ x 0 := (H.length_pos _).le
      simp [F, pantsWindowTest, lengthTest, q, Set.indicator, hPos]
    simp_rw [hTests]
    have hTransfer := (e.sum_comp (fun o : GeneralPlanarOrbit T g n 1 a =>
      T.orbitSum o.val F X))
    change (∑ o : {o : T.Orbit g n 1 // planarClass k (T.cut o)}, T.orbitSum o.val F X) =
      (∑ o : GeneralPlanarOrbit T g n 1 a, T.orbitSum o.val F X) at hTransfer
    rw [hTransfer, ← tsum_fintype (L := .unconditional (GeneralPlanarOrbit T g n 1 a)),
      generalPlanarOrbit_sum_decomposition T X a F,
      generalPlanar_single_remainder_zero H T (by omega) a F X, add_zero,
      ← single_planar_count_eq_star T (by omega) X k L]
    simp only [B, ENNReal.ofReal_natCast]
  have hB : Integrable B (wpProbability G g n) :=
    single_planar_integrable G T MI (by omega) k L
  have hI := actual_signed_waist_integral_bound A hc T MI W0 S hs
    (planarClass k) (planarClass_invariant k) h11 h20 L q hq B hB
    (fun _ => Nat.cast_nonneg _) (hMean.trans (lintegral_congr (fun X => by
      refine Eq.trans ?_ (hEq X)
      apply Finset.sum_congr
      · ext o
        simp only [Finset.mem_univ]
      · intro o _
        rfl)))
  refine ⟨hI.1,?_⟩
  convert hI.2 using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun X => (abs_of_nonneg (by
    unfold U actualWaistClassSum
    exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))).symm

/-- A true cut eligible for the prelimit X.1 error: a nonleading cut or a
planar side with more than the first K possible cusp counts. -/
abbrev x1Candidate (K : ℕ) (D : MulticurveCutData n 1) : Prop :=
  D.components = 1 ∨ (D.components = 2 ∧ ∀ a, 1 ≤ D.genus a) ∨
    ∃ j ∈ Finset.range (n-K-1), planarClass (j+K+2) D

/-- The same simplex selection, enumerated once in the physical SL
primitive catalogue. -/
def originalX1CandidateWaists (X : G.Moduli g n (fun _ => 0)) (K : ℕ) (L : ℝ) :
    Finset (Classes.Primitive (CoherentLift.chosenSourceLift (A.model g n X).surface).group) := by
  let B := A.model g n X
  let l := CoherentLift.chosenSourceLift B.surface
  let β := sourceCuspEquiv W0 g n hs X
  let take (σ : Window B 1 L) := nativeTuple B (hc g n X) l σ 0
  have hTake : Function.Injective take := by
    intro σ τ ht
    have h := (CoherentLift.primitiveEquiv B.surface (hc g n X) B.curves l).injective ht
    apply (oneWindowEquiv B L).injective
    exact Subtype.ext h
  exact (Finset.univ.filter (fun σ => x1Candidate K (descriptor B (hc g n X) l β σ))).map
    ⟨take,hTake⟩

theorem mem_originalX1CandidateWaists
    (X : G.Moduli g n (fun _ => 0)) (K : ℕ) (L : ℝ)
    (c : Classes.Primitive (CoherentLift.chosenSourceLift (A.model g n X).surface).group) :
    let B := A.model g n X
    let l := CoherentLift.chosenSourceLift B.surface
    let β := sourceCuspEquiv W0 g n hs X
    c ∈ originalX1CandidateWaists A hc W0 hs X K L ↔
      ∃ σ : Window B 1 L,
        x1Candidate K (descriptor B (hc g n X) l β σ) ∧
          nativeTuple B (hc g n X) l σ 0 = c := by
  dsimp only
  unfold originalX1CandidateWaists
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]

/-- The original counts whose normalized expectation controls the X.1
candidate catalogue. -/
def originalX1CandidateMajorant (K : ℕ) (L : ℝ)
    (X : G.Moduli g n (fun _ => 0)) : ℝ :=
  (actualWaistClassSum A hc W0 hs (fun D => D.components = 1) L (fun _ => 1) X +
    actualWaistClassSum A hc W0 hs (fun D => D.components = 2 ∧ ∀ c, 1 ≤ D.genus c) L (fun _ => 1) X) +
  ∑ j ∈ Finset.range (n-K-1),
    actualWaistClassSum A hc W0 hs (planarClass (j+K+2)) L (fun _ => 1) X

theorem originalX1CandidateWaists_card_le
    (X : G.Moduli g n (fun _ => 0)) (K : ℕ) (L : ℝ) :
    ((originalX1CandidateWaists A hc W0 hs X K L).card : ℝ) ≤
      originalX1CandidateMajorant A hc W0 hs K L X := by
  let B := A.model g n X
  let l := CoherentLift.chosenSourceLift B.surface
  let β := sourceCuspEquiv W0 g n hs X
  unfold originalX1CandidateWaists originalX1CandidateMajorant actualWaistClassSum
  rw [Finset.card_map, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp only [Nat.cast_one]
  rw [Finset.sum_comm (s := Finset.range _), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro σ _
  let D := descriptor B (hc g n X) l β σ
  let f (j : ℕ) : ℝ := if planarClass (j+K+2) D then 1 else 0
  have hF (j : ℕ) : 0 ≤ f j := by dsimp only [f]; split_ifs <;> norm_num
  change (if x1Candidate K D then (1 : ℝ) else 0) ≤
    ((if D.components = 1 then 1 else 0) +
      (if D.components = 2 ∧ ∀ c, 1 ≤ D.genus c then 1 else 0)) +
        ∑ j ∈ Finset.range (n-K-1), f j
  by_cases h : x1Candidate K D
  · rw [ite_eq_left h]
    rcases h with h₀ | h₁ | ⟨j,hj,hP⟩
    · rw [ite_eq_left h₀]
      refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hF j))
      split_ifs <;> norm_num
    · rw [ite_eq_left h₁]
      refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hF j))
      split_ifs <;> norm_num
    · have ht : 1 ≤ ∑ j ∈ Finset.range (n-K-1), f j := by
        rw [← show f j = 1 from ite_eq_left hP]
        exact Finset.single_le_sum (fun i _ => hF i) hj
      exact ht.trans (le_add_of_nonneg_left (by split_ifs <;> norm_num))
  · rw [ite_eq_right h]
    exact add_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun j _ => hF j)

include MI S in
/-- The expected candidate count divided by the original physical area can
be made arbitrarily small in the positive-density sequence. The cutoff
is fixed before the local observation radius. -/
theorem originalX1CandidateMajorant_eventually_small
    (gs ns : ℕ → ℕ) (hStable : ∀ k, WP.Stable (gs k) (ns k))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun k => (ns k : ℝ) / (gs k : ℝ)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0 ≤ L) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ k in atTop,
      Integrable (originalX1CandidateMajorant A hc W0 (hStable k) K L)
          (wpProbability G (gs k) (ns k)) ∧
        (∫ X, originalX1CandidateMajorant A hc W0 (hStable k) K L X
          ∂wpProbability G (gs k) (ns k)) / physicalArea (gs k) (ns k) ≤ ε := by
  obtain ⟨K,hK⟩ := actual_large_cap_waist_mean_eventually_small P G H T MI gs ns hStable hg
    lam hlam hd L hL (ε/2) (by positivity)
  refine ⟨K,?_⟩
  filter_upwards [hg.eventually_ge_atTop 3, hK,
    original_nonleading_waist_count_area_eventually_small A hc T MI W0 S gs ns hStable hg L hL
      (ε/2) (by positivity)] with k hgk hTail hNon
  let g := gs k
  let n := ns k
  let st := hStable k
  let μ := wpProbability G g n
  let U (X : G.Moduli g n (fun _ => 0)) :=
    actualWaistClassSum A hc W0 st (fun D => D.components = 1) L (fun _ => (1 : ℝ)) X +
    actualWaistClassSum A hc W0 st (fun D => D.components = 2 ∧ ∀ c, 1 ≤ D.genus c) L (fun _ => (1 : ℝ)) X
  let V (j : ℕ) := actualWaistClassSum A hc W0 st (planarClass (j+K+2)) L (fun _ => (1 : ℝ))
  have hOne (j : ℕ) := original_planar_class_mean_le A hc T MI W0 S st hgk (j+K+2) L
  have hV : Integrable (fun X => ∑ j ∈ Finset.range (n-K-1), V j X) μ :=
    integrable_finsetSum _ (fun j _ => (hOne j).1)
  refine ⟨hNon.1.add hV,?_⟩
  change (∫ X, U X + ∑ j ∈ Finset.range (n-K-1), V j X ∂μ) / physicalArea g n ≤ ε
  rw [integral_add hNon.1 hV,add_div]
  suffices h : (∫ X, ∑ j ∈ Finset.range (n-K-1), V j X ∂μ) / physicalArea g n ≤ ε/2 by
    have hn := hNon.2
    linarith only [h,hn]
  apply le_trans _ hTail
  apply div_le_div_of_nonneg_right _ (physicalArea_pos g n st).le
  rw [integral_finsetSum _ (fun j _ => (hOne j).1)]
  unfold generalPlanarTypeTailCount
  push_cast
  rw [integral_finsetSum _ (fun j _ => single_planar_integrable G T MI (by omega) (j+K+2) L)]
  exact Finset.sum_le_sum fun j _ => (hOne j).2

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
