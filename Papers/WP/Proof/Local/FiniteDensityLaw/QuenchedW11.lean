import Papers.WP.Proof.Local.FiniteDensityLaw.W11
import Papers.WP.Proof.Local.TwoRootOriginalLeading.Quenched

/-! The uniform W.11 factorial convergence uses the same actual
native quotient IRS as the annealed and quenched laws of §20.1. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v w z
open Set MeasureTheory Filter
open scoped Topology

namespace WP.V5.Local.FiniteDensityLaw
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.Factorial WP.V5.Local.SpatialInversion WP.V5.Local.SpatialBall
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Local.ParabolicMean WP.V5.MeasuredGeometry WP.V5.RawFibre WP.V5.Local.DoubleSurface
open WP.V5.Stage1.NativeQuotient WP.V5.Stage1.OriginalLeadingPair

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
  (SB : SourceBundle A AC.complete_domain) (W0 : ClassicalWPSource SB)
  (MI : MirzakhaniIntegration G H T) (S0 : ClassicalBorderedSlices W0)

include W0 MI S0 in
/-- The literal W.11 uniform error is taken against the factorial
measure of the same IRS that yields (20.1), (20.2), and mass transport.
The actual finite WP kernel uses the original area normalization
on every stable signature. -/
theorem exists_actual_quenched_uniform_factorial_limit_w11 :
    ∃ η : {lam : ℝ // 0 < lam} → Measure SurfaceGroup,
      ∀ p : {lam : ℝ // 0 < lam},
        let L := unframedQuotientLaw quotientClassicalGeometry (η p)
        IsSurfaceIRS (η p) ∧ AnnealedAt SB quotientClassicalGeometry p.val L ∧
        IsUnimodularHyperbolicLaw quotientClassicalGeometry L ∧
        QuenchedAt SB quotientClassicalGeometry p.val L ∧
        ∀ (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)),
          Tendsto gs atTop atTop →
          Tendsto (fun m => cuspDensity (gs m) (ns m)) atTop (𝓝 p.val) →
          ∀ (R : ℝ) (_hR : 0 ≤ R) (j : ℕ) (_hj : 0 < j),
            let error (m : ℕ) := sSup {b : ℝ | ∃ f : BorelWindowTest R j,
              (∀ a, |f.val a| ≤ 1) ∧
              b = |prelimitWindowIntegral SB (gs m) (ns m) (hs m) R j f.val -
                ∫ a, extendWindowTest f.val a ∂expectedFactorialMeasure
                  ((η p).map (fun Γ => primitiveConfigurationExact Γ R)) j|}
            limsup error atTop = 0 ∧ ∃ C : ℝ, 0 < C ∧
              ∀ d : ℝ, 0 < d → d ≤ R → limsup error atTop ≤ C*d^2 := by
  obtain ⟨F,hF,η,hη⟩ := exists_actual_quenched_and_original_pair_limits A T AC SB W0 MI S0
  obtain ⟨K,hK,hW⟩ := exists_actual_factorial_limit_w11 SB W0 S0
  have hFK := family_ext W0 S0 F K hF hK
  subst K
  refine ⟨η,fun p => ?_⟩
  obtain ⟨hIRS,hA,hMTP,hQ,_,hPrinted,_⟩ := hη p
  refine ⟨hIRS,hA,hMTP,hQ,fun gs ns hs hg hd R hR j hj => ?_⟩
  obtain ⟨_,_,_,hLim⟩ := hW T MI gs ns hs hg p.val p.property hd
  dsimp only
  simp_rw [hPrinted R hR j hj]
  exact (hLim R hR j hj).2

end WP.V5.Local.FiniteDensityLaw
