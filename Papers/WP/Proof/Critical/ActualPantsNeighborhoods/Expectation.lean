import Papers.WP.Proof.Critical.TrueCutExpectation.Expectation
import Papers.WP.Proof.External.GenuineMarkedLengthCut
import Papers.WP.Proof.Critical.CutUniformBoundedFamilyRate
import Papers.WP.Proof.Critical.ComplexShortConfigurationsStatement

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w uT
open scoped UpperHalfPlane MatrixGroups Topology ENNReal
namespace WP.V5.Stage1.BadCarrierRecord
open Set MeasureTheory Filter WP.Critical WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.TrueCutExpectation
variable {Psi:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} Psi}{H:HyperbolicCurveGeometry.{u,v,w} G}

/-- The actual TRUE bad-root pool has its own original critical-regime
measurable half-power majorant. The generic classical length law is applied
internally; no count/expectation/rate result is a source field. Constants
precede ALL critical cusp sequences, with only thresholds depending on n. -/
theorem actual_true_pool_uniform_half_majorant
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,uT} G H)(hcA:CompleteAmbient A)
    {B0:SourceBundle A hcA}(W0:ClassicalWPSource B0)(Slices:ClassicalBorderedSlices W0)
    (MI:MirzakhaniIntegration G H T)
    (beta:∀g n:ℕ,∀_hg:WP.Stable g n,∀X:G.Moduli g n (fun _=>0),
      Fin n≃ParabolicCuspClass (CoherentLift.chosenSourceLift (A.model g n X).surface).group)
    (hlabels:∀g n(hg:WP.Stable g n),SourceLabelsAgree A hcA (beta g n hg) W0 hg)
    (K:ℕ)(W C:ℝ)(hW:0≤W)(c:ℝ)(hc:0<c) :
    UniformSequenceMeasurableHalfPowerMajorant
      (fun g n X=>if hg:WP.Stable g n then
        poolCount (A.model g n X) (hcA g n X)
          (CoherentLift.chosenSourceLift (A.model g n X).surface) (beta g n hg X) W C K
        else 0) c := by
  obtain ⟨B,hB,hRate⟩:=WP.Critical.critical_boundedComplexCutFamilyCount_half_uniform_sequences
    T MI K W hW c hc
  let D:ℝ:=(K+1:ℕ)
  have hD:0<D:=by dsimp only [D];positivity
  refine ⟨D*B,mul_pos hD hB,?_⟩
  intro n hn
  let M : (g:ℕ)→G.Moduli g (n g) (fun _=>0)→ℝ≥0∞:=fun g X=>if hg:WP.Stable g (n g) then
    poolCount (A.model g (n g) X) (hcA g (n g) X)
      (CoherentLift.chosenSourceLift (A.model g (n g) X).surface) (beta g (n g) hg X) W C K else 0
  refine ⟨M,?_⟩
  filter_upwards [hRate n hn,eventually_ge_atTop (max 3 (K+Nat.ceil C+3))] with g hRateG hg0
  have hg3:3≤g:=le_trans (le_max_left _ _) hg0
  have hg:WP.Stable g (n g):=by unfold WP.Stable;omega
  have hex1:(g,n g)≠(1,1):=by intro he;have:=congrArg Prod.fst he;omega
  have hex2:(g,n g)≠(2,0):=by intro he;have:=congrArg Prod.fst he;omega
  have Law:=WP.V5.Stage1.TrueCutClassical.genuine_marked_length_cut A hcA W0 Slices (beta g (n g) hg) hg
  have hMeas:Measurable (M g):=by
    dsimp only [M]
    simp only [dite_eq_left hg]
    exact truePool_measurable A T hcA (beta g (n g) hg) W0 Slices hg Law
      (hlabels g (n g) hg) hex1 hex2 K W C
  refine ⟨hMeas.aemeasurable,fun _=>le_rfl,?_⟩
  have hPool:=truePool_expectation_le_boundedFamily A T hcA (beta g (n g) hg) W0 Slices hg Law
    (hlabels g (n g) hg) hex1 hex2 MI K W C (le_trans (le_max_right _ _) hg0)
  simp only [M,dite_eq_left hg]
  calc
    _≤((K+1:ℕ):ℝ≥0∞)*(∫⁻X,WP.Critical.boundedComplexCutFamilyCount T K W X
      ∂wpProbability G g (n g)):=hPool
    _≤((K+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (B*(g:ℝ)^(-1/2:ℝ)):=mul_le_mul' le_rfl hRateG
    _=ENNReal.ofReal ((D*B)*(g:ℝ)^(-1/2:ℝ)):=by
      rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul hD.le,mul_assoc]

end WP.V5.Stage1.BadCarrierRecord
