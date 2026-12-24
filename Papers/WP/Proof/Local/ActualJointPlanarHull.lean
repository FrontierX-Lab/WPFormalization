import Papers.WP.Proof.Local.ActualJointPlanarFamily.Planar
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalLimitHullCap
import Papers.WP.Proof.Local.SphereFamilyEndpoint.ActualSphereBall
import Papers.WP.Proof.Local.FiniteDensityLaw.OriginalLimitGroup
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! Topology, hull bounds and the genus-zero factorial limits for the actual WP laws. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "R₀" => actualCanonicalWPRestriction I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

namespace WP.V5.Local.JointPlanarFamily

open Set MeasureTheory Filter
open scoped _root_.Topology NNReal UpperHalfPlane MatrixGroups
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Statements WP.V5.Local.SurfaceRooting WP.V5.Local.WindowGroup
open WP.V5.Local.InvariantLaw WP.V5.Local.AreaRootedBalls WP.V5.Local.HyperbolicLaw
open WP.V5.Local.PrimitiveRecovery WP.V5.Local.SpatialInversion WP.V5.Local.DoubleSurface
open WP.V5.Stage1.NativeQuotient
open WP.V5.Local.WindowProbability

theorem joint_infinite_planar_law
    (lam : ℝ) (hlam : 0 < lam) :
    let C := quotientClassicalGeometry
    ∃ eta : Measure SurfaceGroup, IsProbabilityMeasure eta ∧
      (∀ q : PSL2, eta.map (fun Gamma => reframedSurface Gamma q) = eta) ∧
      IsSurfaceIRS eta ∧
      (∀ (gs ns : ℕ → ℕ) (hs : ∀ k, WP.Stable (gs k) (ns k)),
        Tendsto gs atTop atTop →
        Tendsto (fun k => (ns k : ℝ) / (gs k : ℝ)) atTop (𝓝 lam) →
        (∀ R : ℝ, Tendsto (fun k => totalVariationDistance
          ((surfaceRootedWPLaw B₀ (gs k) (ns k) (hs k)).map
            (fun Gamma => primitiveConfigurationExact Gamma R))
          (eta.map (fun Gamma => primitiveConfigurationExact Gamma R))) atTop (𝓝 0)) ∧
        (∀ N : ℕ, Tendsto (fun k => totalVariationDistance
          ((surfaceRootedWPLaw B₀ (gs k) (ns k) (hs k)).map
            (fun Gamma => actualFullWindow Gamma N))
          (eta.map (fun Gamma => actualFullWindow Gamma N))) atTop (𝓝 0)) ∧
        ∀ r : ℝ≥0, Tendsto (fun k => totalVariationDistance
          (wpBallLaw B₀ C (gs k) (ns k) (hs k) r)
          (eta.map (fun Gamma => quotientBall C Gamma r))) atTop (𝓝 0)) ∧
      AnnealedAt B₀ C lam (unframedQuotientLaw C eta) ∧
      IsUnimodularHyperbolicLaw C (unframedQuotientLaw C eta) ∧
      QuenchedAt B₀ C lam (unframedQuotientLaw C eta) ∧
      (∀ᵐ Gamma ∂eta,
        (∀ (K : Set (OrbitSurface Gamma)), IsCompact K →
          ∀ (B : Set K) (p b : ℕ),
            Nonempty (WP.Topology.StandardOrientable.PairModel K B p b) → p = 0) ∧
        area Gamma univ = ⊤) := by
  intro C
  obtain ⟨η, hp, hi, hIRS, hAll, ha, hm, hq, hx⟩ :=
    exists_same_actual_planar_infinite_annealed_quenched A₀ T₀ AC₀ B₀ W₀ μ₀
      (markedBoundarySource J₀).slices C lam hlam
  refine ⟨η, hp, hi, hIRS, ?_, ha, hm, hq, hx⟩
  intro gs ns hs hg hd
  exact hAll gs ns hs (fun k => WP.V5.FiniteMean.actual_wp_mass_nonzero
    (gs k) (ns k) (hs k)) hg hd

section Anchored

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.HyperbolicLaw
open WP.V5.Local.InvariantLaw
open WP.V5.Stage1 WP.V5.Stage1.NativeQuotient WP.V5.Stage1.CyclicMetric
open WP.V5.Stage1.CompactCoreBoundary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain PrimitiveAxisBridge
open WP.V5.Local.ConformalWitness.AnchoredHull
open scoped ENNReal

theorem joint_anchored_hull
    (lam : ℝ) (hlam : 0 < lam) :
    ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧ IsSurfaceIRS η ∧
      AnnealedAt B₀ quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry
        η) ∧
      QuenchedAt B₀ quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry
        η) ∧
      ∀ᵐ Γ ∂η, ∀ l : SL2Lift (Deck Γ),
        let _ : DiscreteTopology (Deck Γ) := Γ.property.1
        let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
        let _ := CoherentLift.lift_discrete (Deck Γ) l
        let _ := CoherentLift.lift_free (Deck Γ) l
        ∀ (Ω : Set (WP.Geometry.HyperbolicModel.OrbitSurface l.group)) (x : ℍ),
          IsOpen Ω → IsConnected Ω → WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
            x ∈ Ω → IsCompact (closure Ω) →
          (HasNativeSmoothBoundary l.group Ω ∨ ∃ D K : Set
            (WP.Geometry.HyperbolicModel.OrbitSurface l.group),
            Ω = D ∪ K ∧ IsOpen D ∧ IsOpen K ∧ IsCompact (closure D) ∧ IsCompact (closure K) ∧
            HasNativeSmoothBoundary l.group D ∧ HasNativeSmoothBoundary l.group K ∧
            NativeBoundariesTransverse l.group D K) →
          let GΩ := originalDomainPSLGroup (Deck Γ) l Ω x
          let Y := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ''
            CoreCover.coreDomain GΩ
          let P := (Measure.hausdorffMeasure 1 : Measure
            (WP.Geometry.HyperbolicModel.OrbitSurface l.group))
          (IsCyclic GΩ → WP.Geometry.HyperbolicModel.OrbitSurface.area l.group Ω ≤ P (frontier
            Ω)) ∧
          (¬ IsCyclic GΩ →
            WP.Geometry.HyperbolicModel.OrbitSurface.area l.group (Ω \ Y) ≤ P (frontier Ω) ∧
            P (frontier Y) ≤ P (frontier Ω) ∧
            ∃ c : Classes.Primitive l.group, ∃ p ∈ interior Y, p ∉ Classes.trace l.group c ∧
              let C := closure (connectedComponentIn (Classes.trace l.group c)ᶜ p)
              WP.Geometry.HyperbolicModel.OrbitSurface.area l.group C ≠ ⊤ ∧ Y ⊆ C ∧ frontier C =
                Classes.trace l.group c ∧
              (P (frontier C)).toReal ≤ (P (frontier Ω)).toReal ∧
              (WP.Geometry.HyperbolicModel.OrbitSurface.area l.group Ω).toReal - (P (frontier
                Ω)).toReal ≤
                (WP.Geometry.HyperbolicModel.OrbitSurface.area l.group C).toReal) :=
  exists_original_wp_irs_with_x5_hull_bounds A₀ T₀ AC₀ B₀ W₀ μ₀
    (markedBoundarySource J₀).slices lam hlam

end Anchored

section Sphere

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.BorderedWP WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.Factorial WP.V5.Local.SurfaceRooting WP.V5.Local.WindowGroup
open WP.V5.Local.HyperbolicLaw WP.V5.Local.Statements WP.V5.Local.DoubleSurface
open WP.V5.Local.AreaRootedBalls WP.V5.Local.PrimitiveRecovery WP.V5.Local.FactorialGroup
open WP.V5.Local.SpatialInversion WP.V5.Local.InvariantLaw WP.V5.RawFibre
open WP.V5.Local.CriticalAllWindows

open Classical in
theorem joint_sphere_factorial :
    ∃ F : FibreFamily G₀,
      (∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation ((W₀).typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f (((markedBoundarySource J₀).slices.typeSource g n
          st).toOriginal L hL (toModuli rho)) =
          WP.V5.ActualSignedFibre.signedFibre
            (WP.V5.ActualCutFibres.representedCoreGroup ((W₀).typeData g n
              st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∃ (eta : ParameterLaw.PositiveDensity → Measure SurfaceGroup) (theta : Measure
        SurfaceGroup),
      IsProbabilityMeasure theta ∧
      let α (ρ : Measure SurfaceGroup) (R : ℝ) (j : ℕ) :=
        expectedFactorialMeasure (ρ.map (fun Γ => primitiveConfigurationExact Γ R)) j
      (∀ p, IsProbabilityMeasure (eta p) ∧
        (∀ (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)),
          (∀ m, (G₀).wpMeasure (gs m) (ns m) (fun _ => 0) univ ≠ 0) →
          Tendsto gs atTop atTop → Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 p.val) →
          ∀ R, Tendsto (fun m => totalVariationDistance
            ((surfaceRootedWPLaw B₀ (gs m) (ns m) (hs m)).map (fun Γ =>
              primitiveConfigurationExact Γ R))
            ((eta p).map (fun Γ => primitiveConfigurationExact Γ R))) atTop (𝓝 0)) ∧
        ∀ (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j),
          (∫ a, extendWindowTest f.val a ∂α (eta p) R j) =
            WP.V5.RootLength.fullPrintedLimitFunctional F p.val R hR j hj f) ∧
      (∀ (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j),
        (∫ a, extendWindowTest f.val a ∂α theta R j) = SphereFamily.criticalTotalFunctional F R
          hR j hj f) ∧
      (∀ R, (∀ p, α (eta p) R 0 = Measure.dirac (fun i : Fin 0 => Fin.elim0 i)) ∧
        α theta R 0 = Measure.dirac (fun i : Fin 0 => Fin.elim0 i)) ∧
      (∀ n (hs : WP.Stable 0 (n + 1)) R,
        prelimitFactorialMeasure B₀ 0 (n + 1) hs R 0 = Measure.dirac (fun i : Fin 0 => Fin.elim0
          i)) ∧
      (∀ (R : ℝ) (_hR : 0 ≤ R) (j : ℕ) (_hj : 0 < j),
        Tendsto (fun p : ParameterLaw.PositiveDensity => sSup {b : ℝ | ∃ f : BorelWindowTest R j,
          (∀ a, |f.val a| ≤ 1) ∧ b = |(∫ a, extendWindowTest f.val a ∂α (eta p) R j) -
            (∫ a, extendWindowTest f.val a ∂α theta R j)|}) ParameterLaw.infinityParameterFilter
              (𝓝 0)) ∧
      ∀ (R : ℝ) (_hR : 0 ≤ R) (j : ℕ) (_hj : 0 < j) (ε : ℝ), 0 < ε →
        ∀ᶠ n : ℕ in atTop, ∀ hs : WP.Stable 0 (n + 1),
          sSup {b : ℝ | ∃ f : BorelWindowTest R j,
            (∀ a, |f.val a| ≤ 1) ∧ b = |(∫ a, extendWindowTest f.val a ∂prelimitFactorialMeasure
              B₀ 0 (n + 1) hs R j) -
              (∫ a, extendWindowTest f.val a ∂α theta R j)|} ≤ ε :=
  exists_actual_genus_zero_factorial_limits_w7 A₀ T₀ AC₀ B₀ W₀ μ₀
    (markedBoundarySource J₀).slices quotientClassicalGeometry

open Classical in
theorem joint_sphere_ball :
    let C := quotientClassicalGeometry
    ∃ F : FibreFamily G₀,
      (∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation ((W₀).typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f (((markedBoundarySource J₀).slices.typeSource g n
          st).toOriginal L hL (toModuli rho)) =
          WP.V5.ActualSignedFibre.signedFibre
            (WP.V5.ActualCutFibres.representedCoreGroup ((W₀).typeData g n
              st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∃ theta : Measure SurfaceGroup, IsProbabilityMeasure theta ∧
      (∀ (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j),
        (∫ a, extendWindowTest f.val a ∂expectedFactorialMeasure
          (theta.map (fun Γ => primitiveConfigurationExact Γ R)) j) =
          SphereFamily.criticalTotalFunctional F R hR j hj f) ∧
      ∀ (ns : ℕ → ℕ) (hs : ∀ i, WP.Stable 0 (ns i + 1)), Tendsto ns atTop atTop →
        (∀ (N j : ℕ), Tendsto (fun i => totalVariationDistance
          (prelimitFactorialMeasure B₀ 0 (ns i + 1) (hs i) N j)
          (expectedFactorialMeasure (theta.map (fun Γ => primitiveConfigurationExact Γ N)) j))
            atTop (𝓝 0)) ∧
        (∀ (N : ℕ), Tendsto (fun i => totalVariationDistance
          ((surfaceRootedWPLaw B₀ 0 (ns i + 1) (hs i)).map (fun Γ => primitiveConfigurationExact
            Γ N))
          (theta.map (fun Γ => primitiveConfigurationExact Γ N))) atTop (𝓝 0)) ∧
        ∀ r : ℝ≥0, Tendsto (fun i => totalVariationDistance (wpBallLaw B₀ C 0 (ns i + 1) (hs i) r)
          (ballLaw C (unframedQuotientLaw C theta) r)) atTop (𝓝 0) :=
  exists_actual_sphere_ball_tv_w7 A₀ T₀ AC₀ B₀ W₀ μ₀
    (markedBoundarySource J₀).slices quotientClassicalGeometry

end Sphere

end WP.V5.Local.JointPlanarFamily
