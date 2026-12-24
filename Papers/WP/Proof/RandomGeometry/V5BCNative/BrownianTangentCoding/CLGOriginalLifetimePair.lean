import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGLifetimeCouplingLift
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGLifetimeTailMass
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGLifetimeTotalVariation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneRadialWienerCanonical

/-! From the published density identity of Curien–Le Gall, Proposition 3,
obtain the full canonical lifetime coupling required by Proposition 4.
The density bound, disintegration and high exterior minimum are proved. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1100000

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace WP.V5.Brownian.TangentCoding

open WP.V5.Brownian.Classical

/-- The classical absolute-continuity identity in Proposition 3, on the
actual scaled radial bridge and the same independent two-sided BES law.
The right-hand side uses only the printed density, not a coupling. -/
def ClassicalCLGLifetimeTripletDensity (hEscape : ClassicalRadialWienerEscapes) : Prop :=
  ∀ (Λ a b : ℝ) (hΛ : 0 < Λ) (ha : 0 < a) (hb : 0 < b), a+b < Λ^4 →
    let ν := originalPlaneTransientLifetimeLaw hEscape
    let P := (scaledExcursionRadialBridgeLaw Λ).toMeasure.map (clgFiniteLifetimeReadout (Λ^4) a b)
    let Q := ν.toMeasure.map (clgPlaneLifetimeReadout a b)
    P = Q.withDensity fun w => ENNReal.ofReal (clgPrintedLifetimeDensity (Λ^4) (Λ^4-(a+b))
      (w.1 ⟨a,⟨ha.le,le_rfl⟩⟩) (w.2.1 ⟨b,⟨hb.le,le_rfl⟩⟩) w.2.2)

/-- For any fixed cutoff and probability budget, the actual lifetime
marginals can be matched in the two end windows with equal high
outside minimum. One deterministic window size works for every
sufficiently large excursion duration. -/
theorem actual_clg_high_lifetime_pair
    (hEscape : ClassicalRadialWienerEscapes)
    (hDensity : ClassicalCLGLifetimeTripletDensity hEscape) (H ε : ℝ)
    (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ a > (0:ℝ), ∃ T₀ > a+a, ∀ (Λ : ℝ), 0 < Λ → T₀ ≤ Λ^4 →
      ∃ Q : ProbabilityMeasure (C(ℝ,ℝ) × PlaneSnakeTransientLifetime),
        Q.toMeasure.map Prod.fst = (scaledExcursionRadialBridgeLaw Λ).toMeasure ∧
        Q.toMeasure.map Prod.snd = (originalPlaneTransientLifetimeLaw hEscape).toMeasure ∧
        ∃ F : Set (C(ℝ,ℝ) × PlaneSnakeTransientLifetime), MeasurableSet F ∧
          1-ε ≤ Q.toMeasure.real F ∧
          ∀ p ∈ F,
            (∀ t ∈ finiteEndWindows (Λ^4) a (Λ^4-a),
              p.1 t = p.2.val.val (tangentTime (Λ^4) a t)) ∧
            sInf (p.1 '' Icc a (Λ^4-a)) = sInf (p.2.val.val '' (Iic ((Λ^4-a)-Λ^4) ∪ Ici a)) ∧
            H < sInf (p.2.val.val '' (Iic ((Λ^4-a)-Λ^4) ∪ Ici a)) := by
  let ν := originalPlaneTransientLifetimeLaw hEscape
  let _ : StandardBorelSpace PlaneSnakeTransientLifetime := planeTransientLifetime_standardBorel
  let _ : Nonempty PlaneSnakeTransientLifetime := by
    have hs : (univ : Set PlaneSnakeTransientLifetime).Nonempty := nonempty_iff_ne_empty.mpr fun he => by
      have h : ν.toMeasure univ = 1 := measure_univ
      rw [he,measure_empty] at h
      exact zero_ne_one h
    obtain ⟨x,_⟩ := hs
    exact ⟨x⟩
  obtain ⟨a,ha,hHigh⟩ := arbitrarily_high_mass_plane_lifetime_tail_minimum ν H (ε/2)
    (by linarith) (by linarith)
  obtain ⟨S,hS⟩ := eventually_atTop.mp
    ((tendsto_clgLifetimeEnvelope_error (a+a)).eventually
      (gt_mem_nhds (show 0 < ε/2 by linarith)))
  let T₀ := max S (a+a+1)
  have h₀ : a+a < T₀ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨a,ha,T₀,h₀,?_⟩
  intro Λ hΛ hT₀
  let T := Λ^4
  have hT : a+a < T := h₀.trans_le hT₀
  let P := scaledExcursionRadialBridgeLaw Λ
  let f := clgFiniteLifetimeReadout T a a
  let g := clgPlaneLifetimeReadout a a
  have hf : Measurable f := measurable_clgFiniteLifetimeReadout T a a hT.le
  have hg : Measurable g := measurable_clgPlaneLifetimeReadout a a
  obtain ⟨Q,hQ₁,hQ₂,hFail⟩ := exists_path_coupling_of_projected_totalVariation P ν f g hf hg
  have hTV := clgLifetimeTriplet_totalVariation_le (P.map f) (ν.map g) T (a+a)
    (by positivity) hT (fun w => w.1 ⟨a,⟨ha.le,le_rfl⟩⟩)
    (fun w => w.2.1 ⟨a,⟨ha.le,le_rfl⟩⟩) (fun w => w.2.2)
    (hDensity Λ a a hΛ ha ha hT)
  let E : Set (C(ℝ,ℝ) × PlaneSnakeTransientLifetime) := {p | f p.1 = g p.2}
  let G : Set (C(ℝ,ℝ) × PlaneSnakeTransientLifetime) := {p | H < (g p.2).2.2}
  have hE : MeasurableSet E := measurableSet_eq_fun (hf.comp measurable_fst) (hg.comp measurable_snd)
  have hG : MeasurableSet G :=
    measurableSet_lt measurable_const (hg.comp measurable_snd).snd.snd
  have hEbad : Q.toMeasure.real Eᶜ < ε/2 := by
    change Q.toMeasure.real {p | f p.1 ≠ g p.2} < ε/2
    rw [hFail]
    exact hTV.trans_lt (hS T ((le_max_left _ _).trans hT₀))
  have hGval : Q.toMeasure.real G = ν.toMeasure.real {X | H < (g X).2.2} := by
    unfold Measure.real
    rw [← hQ₂,Measure.map_apply measurable_snd (measurableSet_lt measurable_const hg.snd.snd)]
    rfl
  have hGbad : Q.toMeasure.real Gᶜ < ε/2 := by
    rw [measureReal_compl hG,probReal_univ,hGval]
    exact (sub_lt_comm).mp hHigh
  let F := E ∩ G
  have hF := hE.inter hG
  have hFbad : Q.toMeasure.real Fᶜ < ε := by
    change Q.toMeasure.real (E∩G)ᶜ < ε
    rw [compl_inter]
    exact (measureReal_union_le Eᶜ Gᶜ).trans_lt (by linarith)
  refine ⟨Q,hQ₁,hQ₂,F,hF,?_,?_⟩
  · rw [measureReal_compl hF,probReal_univ] at hFbad
    linarith
  · intro p hp
    have hEq : clgFiniteLifetimeReadout T a a p.1 = clgPlaneLifetimeReadout a a p.2 := hp.1
    have hLife := clg_lifetime_match_of_equal_readout T a a ha ha hT p.1 p.2 hEq
    refine ⟨hLife.1,hLife.2,?_⟩
    have hpHigh : H < (clgPlaneLifetimeReadout a a p.2).2.2 := hp.2
    rw [clgPlaneLifetimeReadout_minimum a a ha ha] at hpHigh
    rw [show (Λ^4-a)-Λ^4 = -a by ring]
    exact hpHigh

end WP.V5.Brownian.TangentCoding
