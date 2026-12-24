import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalPrelimit
import Papers.WP.Proof.Local.ActualJointPrintedFamily.Family
import Papers.WP.Proof.Local.HyperbolicLawReconstruction.DensitySequence

/-! The finite-side assertion of X.1 on the same actual positive-density
IRS produced by W.4, with no additional local convergence assumption. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Statements WP.V5.Local.HyperbolicLaw WP.V5.Local.InvariantLaw
open WP.V5.Stage1 WP.V5.Stage1.NativeQuotient
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

/-- For each positive finite cusp density the original W.4 IRS,
whose unframed law has (20.1) and (20.2), also has exactly one finite
side for every actual simple closed geodesic almost surely. -/
theorem exists_original_wp_irs_with_unique_finite_waist_sides
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H)
    (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (SB : SourceBundle A AC.complete_domain) (W0 : ClassicalWPSource SB)
    (MI : MirzakhaniIntegration G H T) (S : ClassicalBorderedSlices W0)
    (lam : ℝ) (hlam : 0 < lam) :
    ∃ μ : Measure SurfaceGroup,
      IsProbabilityMeasure μ ∧ IsSurfaceIRS μ ∧
      AnnealedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry μ) ∧
      QuenchedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry μ) ∧
      ∀ᵐ Γ ∂μ,
        (∀ (K : Set (OrbitSurface Γ)), IsCompact K →
          ∀ (B : Set K) (g b : ℕ),
            Nonempty (WP.Topology.StandardOrientable.PairModel K B g b) → g = 0) ∧
        area Γ univ = ⊤ ∧
        ∀ l : SL2Lift (Deck Γ),
          let := CoherentLift.lift_discrete (Deck Γ) l
          let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
          let := CoherentLift.lift_free (Deck Γ) l
          ∀ c : Classes.Primitive l.group,
            InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
              (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) →
            ∃! U : Set (WP.Geometry.HyperbolicModel.OrbitSurface l.group),
              WP.Geometry.HyperbolicModel.OrbitSurface.area l.group U ≠ ⊤ ∧
              ∃ x ∉ Classes.trace l.group c, U = connectedComponentIn (Classes.trace l.group c)ᶜ x := by
  obtain ⟨_,_,η,hη⟩ := JointPrintedFamily.exists_same_actual_joint_full_printed_factorial_family
    A T AC SB W0 MI S quotientClassicalGeometry
  let p : {lam : ℝ // 0 < lam} := ⟨lam,hlam⟩
  obtain ⟨hProb,_,hIRS,hLimit,hAnnealed,_,hQuenched,hGeo,_,_⟩ := hη p
  let := hProb
  obtain ⟨gs,ns,hs,hMass,hg,hd⟩ := exists_positive_wp_density_sequence P G lam hlam.le
  refine ⟨η p,hProb,hIRS,hAnnealed,hQuenched,?_⟩
  have hSides := ae_unique_finite_waist_side_on_original_wp_limit A AC.complete_domain T MI W0 S
    quotientClassicalGeometry gs ns hs hMass hg lam hlam hd (η p) (hLimit gs ns hs hMass hg hd).2.1
  filter_upwards [hGeo,hSides] with Γ hΓ hSide
  exact ⟨hΓ.1,hΓ.2,hSide⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
