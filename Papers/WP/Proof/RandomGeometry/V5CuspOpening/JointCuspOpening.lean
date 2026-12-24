import Papers.WP.Proof.RandomGeometry.ActualRibHeight
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.JointPhysicalOpeningMixture

/-! The original WP opening lemma on the joint source with its own
physical root height, energy, area, and exact probability mixture. -/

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

namespace WP.V5.CuspOpening

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal _root_.Topology
open WP.V5.Brownian.BC
open WP.V5.Brownian.BC.Common
open WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.OpeningHead
open WP.External
open WP.External.HyperbolicPacking
open WP.V5.Local
open WP.V5.Local.WPSource
open WP.V5.Local.Joint
open WP.V5.Brownian
open WP.V5.Brownian.BC.CoefficientRoot
open WP.Geometry.HyperbolicModel
open WP.V5.Local.Representation
open WP.V5.Local.BorderedSource
open WP.V5.DenseGeometry
open WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift
open WP.V5.Local.CoreMarking
open WP.V5.Local.BasedCarrier
open OpeningHead
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Stage1.ReferenceCutModel
open WP.Geometry.HyperbolicModel.ConvexDomain
open SideDevelopment
open WP.V5.Brownian.BC.FiniteForestGeometry

set_option maxHeartbeats 4200000 in
-- The simultaneous old cusp and opened labelled surfaces use the identical strict shape.
/-- The full coupling and energy transport lemma on the actual joint WP law.
The constants are independent of all other short curves and the number of cusps. -/
theorem joint_wp_cusp_opening :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (N : ℕ) (hs : WP.Stable 0 (N + 2)) (L : ℝ) (hL : 0 < L),
      let B := B₀
      let W := (W₀).typeData 0 (N + 2) hs
      let F := actualFiniteWPNormalizedGeometrySource
      let D := actualFiniteWPDictionary W
      let S := (J₀).typeSource 0 (N + 2) hs
      let l := oneBoundaryLengths (N + 2) L
      let p := cuspVolume G₀ 0 (N + 2) / wpVolume G₀ 0 (N + 2) l
      ∃ decode : FiniteTree × Equiv.Perm (Fin N) → (G₀).Moduli 0 (N + 2) l,
      Measurable decode ∧
      (∀ i y, PositiveDegreeOneOpeningGeometry S hL i y
        (decode (actualFiniteWPLabelledShapeCode i y))) ∧
      let openCusp := decode ∘ D.encode
      Measurable openCusp ∧
      (∃ R : Measure ((G₀).Moduli 0 (N + 2) l), IsProbabilityMeasure R ∧
        oneBoundaryWPProbability G₀ (N + 2) L =
          ENNReal.ofReal p • Measure.map openCusp (wpProbability G₀ 0 (N + 2)) +
            ENNReal.ofReal (1 - p) • R) ∧
      0 ≤ 1 - p ∧ 1 - p ≤ C*L^2 ∧
      ∃ H_Q : (G₀).Moduli 0 (N+2) (fun _ => 0) → ℝ, Measurable H_Q ∧
        (∀ h : ℝ, 2 ≤ h → wpProbability G₀ 0 (N+2) {X | h < H_Q X} ≤ ENNReal.ofReal (C/h^2)) ∧
        ∀ᵐ X ∂wpProbability G₀ 0 (N+2),
          ∃ ht : StrictAdmissible 0 (D.encode X).1.1 (D.encode X).1.2,
            let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
            let R := F.realize t
            let U := W.sourceCusps X
            let Γ := U.lift.group
            letI := U.discrete
            letI := U.free
            ∃ Q : SL(2,ℝ),
              (Deck (B.group 0 (N+2) hs X)).map (MulAut.conj
                (QuotientGroup.mk Q : PSL2)).toMonoidHom =
                holonomyGroup R.geometry.atlas ∧
              (QuotientGroup.mk Q : PSL2) * (U.peripheral.generator 0 : PSL2) *
                  (QuotientGroup.mk Q : PSL2)⁻¹ = (QuotientGroup.mk (openingMatrix 0) : PSL2) ∧
              ∃ ribs : Set ℍ,
                (if N = 1 then ribs = oldOpeningTriplyPuncturedRibs t.val R else
                  ∃ v ∈ oldOpeningRootVoronoiCorner t R,
                    oldOpeningRootVoronoiStem t R = {z : ℍ | z.re=v.re ∧ v.im≤z.im} ∧
                    ribs = oldOpeningLeftRibAt v ∪ oldOpeningRightRibAt v) ∧
                IsGreatest (UpperHalfPlane.im '' ribs) (H_Q X) ∧
                let ΓL := openingFoldSurfaceGroup R.geometry.atlas (openingStrength L)
                  (openingStrength_pos hL).le
                let lift := openingFoldCoherentLift R.geometry.atlas (openingStrength L)
                  (openingStrength_pos hL).le
                letI := native_free_of_torsionFree _ ΓL.property.2
                letI := lift_discrete (Deck ΓL) lift
                letI := lift_free (Deck ΓL) lift
                ∃ η : BorderedWP.MarkedRepresentation W.referencePeripheral l,
                  S.toOriginal _ (oneBoundaryLengths_nonneg _ _ hL.le) (toModuli η) = openCusp X ∧
                  (markedImage η).val.group = ΓL.val.group ∧
                  ∀ (φ : OrbitSurface Γ → ℝ) (M : NNReal) (Y : ℝ),
                    max (H_Q X) 1 < Y → L*Y ≤ ε → LipschitzWith M φ →
                    (∀ q, φ q ∈ Icc (0:ℝ) 1) →
                    OrbitSurface.area Γ (Function.support φ) < ⊤ →
                    weakEnergy Γ (fun q => (φ q:ℂ)) < ⊤ →
                    (∀ y ≥ Y, ∀ (hy : 0 < y) (x : ℝ),
                      φ (OrbitSurface.projection Γ (Q⁻¹ • openingRailPoint x y hy)) = 1) →
                    let a := OrbitSurface.area Γ (Function.support φ)+ENNReal.ofReal (C*L)
                    let E := weakEnergy Γ (fun q => (φ q:ℂ))+ENNReal.ofReal (C*(M:ℝ)^2*L^2*Y)
                    a < ⊤ ∧ E < ⊤ ∧ HasLiftedOpeningH1Cutoff ΓL lift a E := by
  obtain ⟨ε,C_E,hε,hC_E,hOpen⟩ := joint_physical_opening_mixture_gluing_energy
  obtain ⟨C_H,_,hHeight⟩ := joint_actual_rib_tail
  let C := max C_E (max C_H (1/16))
  have hEC : C_E ≤ C := le_max_left _ _
  have hHC : C_H ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hQC : (1:ℝ)/16 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨ε,C,hε,hC_E.trans_le hEC,?_⟩
  intro N hs L hL B W F D S l p
  have hN : 1 ≤ N := by unfold WP.Stable at hs; omega
  obtain ⟨f,hf,hF,hg,_,h0,hDef,hLaw,hMatch⟩ := hOpen N hs L hL
  obtain ⟨H_Q,hHQ,hTail,hOld⟩ := hHeight N hN hs
  refine ⟨f,hf,hg,hF,hLaw,h0,hDef.trans ?_,H_Q,hHQ,?_,?_⟩
  · calc
      L^2/16 = (1/16:ℝ)*L^2 := by ring
      _ ≤ C*L^2 := mul_le_mul_of_nonneg_right hQC (sq_nonneg L)
  · intro h hh
    exact (hTail h hh).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hHC (sq_nonneg h)))
  filter_upwards [hOld,hMatch] with X hOld hMatched
  obtain ⟨ht,q,hGroup,hRoot,ribs,hRibs,hGreatest⟩ := hOld
  obtain ⟨Q,rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨ht,Q,hGroup,hRoot,ribs,hRibs,hGreatest,?_⟩
  obtain ⟨ht',⟨η,hη,hPositive⟩,_,_,_,_,_,hCutoff⟩ := hMatched
  have hEq : ht' = ht := Subsingleton.elim _ _
  subst ht'
  refine ⟨η,hη,hPositive,?_⟩
  intro φ M Y hY hSmall hφ hRange hAreaFin hEnergyFin hStrip
  have hY₁ : 1 < Y := (le_max_right _ _).trans_lt hY
  have hY₀ := zero_lt_one.trans hY₁
  obtain ⟨f,gx,gy,hCont,hLocal,hValues,hPlateau,hMemLp,hGrad,hA,hE⟩ :=
    hCutoff Q hGroup φ M Y hY₁ hSmall hφ hRange hStrip
  have hCompare : C_E*(M:ℝ)^2*L^2*Y ≤ C*(M:ℝ)^2*L^2*Y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hEC (sq_nonneg _)) (sq_nonneg _)) hY₀.le
  refine ⟨ENNReal.add_lt_top.mpr ⟨hAreaFin,ENNReal.ofReal_lt_top⟩,
    ENNReal.add_lt_top.mpr ⟨hEnergyFin,ENNReal.ofReal_lt_top⟩,?_⟩
  exact ⟨f,gx,gy,hCont,hLocal,hValues,hPlateau,hMemLp,hGrad,
    hA.trans (le_add_right le_rfl),
    hE.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hCompare))⟩

end WP.V5.CuspOpening
