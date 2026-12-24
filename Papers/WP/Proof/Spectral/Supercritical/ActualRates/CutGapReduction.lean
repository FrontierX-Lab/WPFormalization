import Papers.WP.Proof.Spectral.Supercritical.ActualRates.ShortWaistBranches
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.SourceCutGapEvent

/-! The original short-cut geometry supplies the whole source event in (17.2)
once the remaining same-lift Neumann estimate in (17.5) is available. -/

noncomputable section
set_option autoImplicit false
universe u v w z

namespace WP.V5.Stage1.SupercriticalActualRates
open WP WP.External WP.RandomGeometry WP.V5.DenseGeometry WP.V5.EndpointCuts
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local.WPSource WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.V5.Stage1.FermiCollar
open Filter Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB)
  (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)

include C MI in
/-- Reduction of the original full source event to the remaining actual
Neumann gap estimate on the components of the full short cut. -/
theorem supercritical_cut_gap_event_of_neumann_gaps
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g:ℝ) ≤ M*g) (a : ℝ)
    (hNeumann : ∃ Bad : (g : ℕ) → Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (Bad g)) ∧
      Tendsto (fun g => (wpProbability G g (n g)).real (Bad g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop, ∀ X ∉ Bad g, ∀ (hs : Stable g (n g))
        (r : ℕ) (f : Fin r → H.Primitive g (n g) X)
        (o : T.Orbit g (n g) r) (_ : T.orbitMem o X f),
        (∀ c, H.length c ≤ (supercriticalCutoffs (primitivePlanarEffectiveScale g (n g)) 1).1 ↔
          c ∈ range f) →
        let B := A.model g (n g) X
        let hc := AC.complete_domain g (n g) X
        let l := sourceLift W g (n g) hs X
        letI : DiscreteTopology l.group := source_lift_discrete B.surface l
        letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
        let F := cutClasses B.surface hc B.curves l (physicalCut A X f)
        ∀ p (hp : p ∈ cutOpen l.group F), originalNeumannVarianceGap
          (pieceGroup l.group F p) (pieceDomain l.group F p)
          (pieceDomain_interior_nonempty l.group F p hp)
          (supercriticalPieceGap (primitivePlanarEffectiveScale g (n g)) a)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C_M ≥ C₀,
      SupercriticalCutGapEvent A T AC Cuts W n a C_M := by
  obtain ⟨C₀,hC₀,hGeometry⟩ := actual_short_waist_cut_tree_high_probability T MI A AC Cuts C
    n hn M hM hDensity
  obtain ⟨B,bMeas,bSmall,bGap⟩ := hNeumann
  refine ⟨C₀,hC₀,?_⟩
  intro C_M hCM
  obtain ⟨D,dMeas,dSmall,dGeom⟩ := hGeometry C_M hCM
  refine ⟨fun g => D g ∪ B g, fun g => (dMeas g).union (bMeas g),?_,?_⟩
  · have h := dSmall.add bSmall
    rw [add_zero] at h
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h
    exact Eventually.of_forall fun g => by
      let _ := wpProbability_isFinite G g (n g)
      exact measureReal_union_le _ _
  filter_upwards [dGeom,bGap,eventually_ge_atTop (1 : ℕ)] with g hD hB hg
  intro X hX
  obtain ⟨r,f,o,hf,root,side,hShort,_,hRoot,_,hSide,_,_,_,hLift⟩ :=
    hD X (fun h => hX (Or.inl h))
  refine ⟨r,f,o,hf,root,side,?_,?_,?_,?_⟩
  · intro c
    rw [mem_pruningWaists]
    constructor
    · exact fun h => (hShort c).mp h.1
    · rintro ⟨j,rfl⟩
      exact ⟨(hShort _).mpr (mem_range_self _), _, (hSide j).2.2.2.1⟩
  · rw [← (Cuts.cut o X f hf).genus_eq, hRoot]
    omega
  · intro j
    exact ⟨(hSide j).1,(hSide j).2.1,(hSide j).2.2.2.1,(hSide j).2.2.2.2⟩
  · intro hs
    obtain ⟨p,hp,hImages⟩ := hLift (sourceLift W g (n g) hs X)
    refine ⟨p,hp,hImages,?_⟩
    intro j
    exact hB X (fun h => hX (Or.inr h)) hs r f o hf hShort (p j) (hp j)

end WP.V5.Stage1.SupercriticalActualRates
