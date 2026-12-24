import Papers.WP.Proof.Local.SurfaceRooting.CuspOccupation
import Papers.WP.Proof.RandomGeometry.ActualCuspOccupationDensity
import Papers.WP.Proof.Local.ActualJointPlanarFamily.FullWindows
import Papers.WP.Proof.Local.FiniteFactorial.EventTV

/-! Formula (20.5) on the same actual finite-density WP local law as
(20.1) and Appendix W. The original finite area laws and the existing
full-window convergence identify the event probability. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w z
namespace WP.V5.Local.JointPlanarFamily

open Set Filter MeasureTheory
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Statements WP.V5.Local.SurfaceRooting WP.V5.Local.WindowGroup
open WP.V5.Local.InvariantLaw WP.V5.Local.AreaRootedBalls WP.V5.Local.HyperbolicLaw
open WP.V5.Local.BallBorel WP.V5.Local.Factorial.TVProof
open WP.V5.RandomGeometry
open scoped _root_.Topology MatrixGroups UpperHalfPlane NNReal

section Transfer

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A} {SB : SourceBundle A hcomplete}

/-- Formula (20.5) for any existing actual full-window limit of the
canonical WP area/angle law. The finite source probabilities are derived
from physical cusp areas and the original Gauss–Bonnet normalization. -/
theorem cusp_occupation_of_source_full_window_tv
    (W0 : ClassicalWPSource SB) (gs ns : ℕ → ℕ)
    (hs : ∀ k, WP.Stable (gs k) (ns k))
    (hpos : ∀ k, G.wpMeasure (gs k) (ns k) (fun _ => 0) univ ≠ 0)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun k => (ns k : ℝ) / (gs k : ℝ)) atTop (𝓝 lam))
    (eta : Measure SurfaceGroup) [IsFiniteMeasure eta]
    (hTV : ∀ N : ℕ, Tendsto (fun k => totalVariationDistance
        ((surfaceRootedWPLaw SB (gs k) (ns k) (hs k)).map
          (fun Γ => actualFullWindow Γ N))
        (eta.map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0))
    (b : ℝ) (hb : 0 < b) (hb2 : b ≤ 2) :
    (eta {Γ | Γ.val ∈ shortParabolicRootEvent (2 * Real.arsinh (b/2))}).toReal =
      b * lam / (2 * Real.pi * (2 + lam)) := by
  let nu := fun k => surfaceRootedWPLaw SB (gs k) (ns k) (hs k)
  let (k : ℕ) : IsProbabilityMeasure (nu k) :=
    surfaceRootedWPLaw_isProbability SB (gs k) (ns k) (hs k) (hpos k)
  let R := 2 * Real.arsinh (b/2)
  let S : Set SurfaceGroup := {Γ | Γ.val ∈ shortParabolicRootEvent R}
  obtain ⟨N,hN⟩ := exists_nat_gt R
  have hle (k : ℕ) : |((nu k) S).toReal - (eta S).toReal| ≤
      totalVariationDistance ((nu k).map (fun Γ => actualFullWindow Γ N))
        (eta.map (fun Γ => actualFullWindow Γ N)) := by
    have h := event_le_totalVariationDistance ((nu k).map (fun Γ => actualFullWindow Γ N))
      (eta.map (fun Γ => actualFullWindow Γ N)) (shortParabolicWindowEvent R)
      (measurableSet_shortParabolicWindowEvent R)
    rw [← shortParabolicRootEvent_measure_eq_window (nu k) R N hN.le,
      ← shortParabolicRootEvent_measure_eq_window eta R N hN.le] at h
    exact h
  have ha : Tendsto (fun k => |((nu k) S).toReal - (eta S).toReal|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) hle (hTV N)
  have hdiff : Tendsto (fun k => ((nu k) S).toReal - (eta S).toReal) atTop (𝓝 0) :=
    by simpa only [← Real.norm_eq_abs] using (tendsto_zero_iff_norm_tendsto_zero).mpr ha
  have hconv : Tendsto (fun k => ((nu k) S).toReal) atTop (𝓝 ((eta S).toReal)) :=
    by simpa only [sub_add_cancel, zero_add] using hdiff.add_const ((eta S).toReal)
  have hnum := cusp_occupation_finite_density_limit gs ns b lam hlam hg hd
  apply tendsto_nhds_unique hconv
  apply hnum.congr'
  exact Eventually.of_forall fun k =>
    (surfaceRootedWPLaw_cusp_occupation W0 (gs k) (ns k) (hs k) (hpos k) b hb hb2).symm

end Transfer

section SameLaw

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{0,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (SB : SourceBundle A AC.complete_domain)
  (W0 : ClassicalWPSource SB) (MI : MirzakhaniIntegration G H T)
  (Slices : ClassicalBorderedSlices W0)

include W0 MI Slices in
/-- The actual common annealed/quenched WP witness of (20.1) has the
cusp occupation probability (20.5). Its full-window limit continues to
hold on the same probability measure for all original source sequences. -/
theorem exists_same_actual_full_window_cusp_occupation
    (C : QuotientClassicalGeometry) (lam : ℝ) (hlam : 0 < lam) :
    ∃ eta : Measure SurfaceGroup, IsProbabilityMeasure eta ∧
      IsSurfaceIRS eta ∧
      AnnealedAt SB C lam (unframedQuotientLaw C eta) ∧
      QuenchedAt SB C lam (unframedQuotientLaw C eta) ∧
      (∀ (gs ns : ℕ → ℕ) (hs : ∀ k, WP.Stable (gs k) (ns k)),
        (∀ k, G.wpMeasure (gs k) (ns k) (fun _ => 0) univ ≠ 0) →
        Tendsto gs atTop atTop →
        Tendsto (fun k => (ns k : ℝ) / (gs k : ℝ)) atTop (𝓝 lam) →
        ∀ N : ℕ, Tendsto (fun k => totalVariationDistance
          ((surfaceRootedWPLaw SB (gs k) (ns k) (hs k)).map
            (fun Γ => actualFullWindow Γ N))
          (eta.map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0)) ∧
      ∀ b : ℝ, 0 < b → b ≤ 2 →
        (eta {Γ | Γ.val ∈ shortParabolicRootEvent (2 * Real.arsinh (b/2))}).toReal =
          b * lam / (2 * Real.pi * (2 + lam)) := by
  obtain ⟨eta, hprob, _, hIRS, hAll, hAnnealed, _, hQuenched⟩ :=
    exists_same_actual_full_window_annealed_quenched A T AC SB W0 MI Slices C lam hlam
  let := hprob
  refine ⟨eta, hprob, hIRS, hAnnealed, hQuenched, ?_, ?_⟩
  · intro gs ns hs hpos hg hd
    exact (hAll gs ns hs hpos hg hd).2.1
  · intro b hb hb2
    obtain ⟨gs, ns, hs, hpos, hg, hd⟩ := exists_positive_wp_density_sequence P G lam hlam.le
    exact cusp_occupation_of_source_full_window_tv W0 gs ns hs hpos lam hlam.le hg hd eta
      (hAll gs ns hs hpos hg hd).2.1 b hb hb2

end SameLaw
end WP.V5.Local.JointPlanarFamily
