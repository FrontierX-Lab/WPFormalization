import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.RawFunctions
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.BandObservation
import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.DisjointObservations
import Papers.WP.Proof.Spectral.CriticalMatching.Complement.ActualObservationInjection

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.LiteralCutTransplant
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.CriticalMatching WP.V5.Stage1.CriticalProjection WP.V5.Stage1.CriticalComplement
open WP.V5.Stage1.LocalTrialTransport WP.V5.Stage1.CuspObservation WP.V5.Stage1.IsometricTransplant
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped UpperHalfPlane MatrixGroups

/-- Actual cut-cover version of the deterministic source15.8(b) estimate.
The actual target sets are FIXED to the literal subgroup images; no unknown
existential bands, chosen local charts or assumed area compatibility remain.
The source raw observation/residual hypotheses are the inputs of part(a).
Injective/disjoint actual neighborhoods remain geometric premises here, not
new random-event or statistical-law fields. -/
theorem literal_cut_observation_injection_transported {k : ℕ}
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (t b ζ : ℝ) (ht : t<1/4) (hb : 0<b) (hζ : 0≤ζ)
    (hnc : ¬IsCompact (univ : Set (ActualPDE.Surface Γ)))
    [FiniteDimensional ℂ (actualWindowSpace Γ hG t)]
    (β : Fin k → ℝ) (hβ : ∀ i,β i∈Icc b (t-b))
    (F : Fin k → Finset (Classes.Primitive Γ)) (z : Fin k → ℍ)
    (U : ∀ i,Set (ActualPDE.Surface (FiniteCut.pieceGroup Γ (F i) (z i)))) (hU : ∀ i,IsOpen (U i))
    (hinj : ∀ i,Set.InjOn (FiniteCut.ambientMap Γ (F i) (z i)) (U i))
    (hdis : Pairwise (fun i j => Disjoint
      (FiniteCut.ambientMap Γ (F i) (z i) '' U i) (FiniteCut.ambientMap Γ (F j) (z j) '' U j)))
    (A : ∀ i,Set (ActualPDE.Surface (FiniteCut.pieceGroup Γ (F i) (z i)))) (hA : ∀ i,MeasurableSet (A i))
    (hAU : ∀ i,A i ⊆ U i) (hfin : ∀ i,ActualPDE.surfaceArea (FiniteCut.pieceGroup Γ (F i) (z i)) (A i)≠⊤)
    (hpos : ∀ i,0<ActualPDE.surfaceArea (FiniteCut.pieceGroup Γ (F i) (z i)) (A i))
    (u v : ∀ i,ActualPDE.Surface (FiniteCut.pieceGroup Γ (F i) (z i)) → ℂ)
    (hu : ∀ i,ActualPDE.IsSmoothSquareIntegrable (FiniteCut.pieceGroup Γ (F i) (z i)) (u i))
    (hv : ∀ i,MemLp (v i) 2 (ActualPDE.surfaceArea (FiniteCut.pieceGroup Γ (F i) (z i))))
    (hc : ∀ i,HasCompactSupport (u i)) (hs : ∀ i,tsupport (u i) ⊆ U i)
    (hd : ∀ i w,ActualPDE.positiveHyperbolicExpression (FiniteCut.pieceGroup Γ (F i) (z i)) (u i) w=v i (OrbitSurface.projection (FiniteCut.pieceGroup Γ (F i) (z i)) w))
    (hobs : ∀ i,inner ℂ (normalizedObservationL2 (FiniteCut.pieceGroup Γ (F i) (z i)) (A i) (hA i) (hfin i)) ((hu i).2.toLp (u i))=1)
    (hres : ∀ i,‖(hv i).toLp (v i)-(β i:ℂ) • (hu i).2.toLp (u i)‖≤ζ) :
    let B := fun i => FiniteCut.ambientMap Γ (F i) (z i) '' A i
    ∃ (f : Fin k → (ActualOperator.laplacian Γ hG).domain) (hB : ∀ i,MeasurableSet (B i))
      (hfinB : ∀ i,ActualPDE.surfaceArea Γ (B i)≠⊤),
      let h := fun i => normalizedObservationL2 Γ (B i) (hB i) (hfinB i)
      (∀ i, ((f i : ActualPDE.L2Space Γ) : ActualPDE.Surface Γ → ℂ)
        =ᵐ[ActualPDE.surfaceArea Γ] transport (cutCoverHomeomorph Γ (F i) (z i) (U i) (hU i) (hinj i))
          (fun x => u i x.val)) ∧
      Orthonormal ℂ h ∧
      (∀ i,‖ActualOperator.laplacian Γ hG (f i)-(β i:ℂ) • (f i:ActualPDE.L2Space Γ)‖≤ζ) ∧
      (actualCuspObservation Γ h).comp (actualTrialMap Γ (fun i => (f i:ActualPDE.L2Space Γ)))=
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k)) ∧
      ‖actualCuspObservation Γ h‖≤1 ∧
      (∀ i,‖actualWindowProjection Γ hG t (f i)-(f i:ActualPDE.L2Space Γ)‖≤ζ/b) ∧
      ‖((actualCuspObservation Γ h).comp (actualWindowSpace Γ hG t).subtypeL).comp
        (actualProjectedTrialMap Γ hG t (fun i => (f i:ActualPDE.L2Space Γ)))-
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k))‖≤Real.sqrt k*(ζ/b) ∧
      (Module.finrank ℂ (actualWindowSpace Γ hG t)=k → Real.sqrt k*(ζ/b)<1 →
        Function.Injective ((actualCuspObservation Γ h).comp (actualWindowSpace Γ hG t).subtypeL)) := by
  classical
  let V := fun i => FiniteCut.ambientMap Γ (F i) (z i) '' U i
  have hV (i : Fin k) : IsOpen (V i) := cutCoverHomeomorph_target_open Γ (F i) (z i) (U i) (hU i)
  let e := fun i => cutCoverHomeomorph Γ (F i) (z i) (U i) (hU i) (hinj i)
  let uf := fun i => transport (e i) (fun x : U i => u i x.val)
  let vg := fun i => transport (e i) (fun x : U i => v i x.val)
  let B := fun i => FiniteCut.ambientMap Γ (F i) (z i) '' A i
  choose hF hL hstate using fun i => literal_cut_raw_trial_transport Γ (F i) (z i) (U i) (hU i) (hinj i)
    (u i) (v i) (hu i) (hv i) (hc i) (hs i) (hd i) (β i)
  have hArea (i : Fin k) : ActualPDE.surfaceArea Γ (B i)=ActualPDE.surfaceArea (FiniteCut.pieceGroup Γ (F i) (z i)) (A i) :=
    cutCover_area_image Γ (F i) (z i) (A i) (hA i) ((hinj i).mono (hAU i))
  have hB (i : Fin k) : MeasurableSet (B i) := by
    have he := cut_transportedSet_eq_image Γ (F i) (z i) (U i) (hU i) (hinj i) (A i) (hAU i)
    change MeasurableSet (FiniteCut.ambientMap Γ (F i) (z i) '' A i)
    exact he ▸ transportedSet_measurable (hU i) (hV i) (e i) (A i) (hA i)
  have hfinB (i : Fin k) : ActualPDE.surfaceArea Γ (B i)≠⊤ := (hArea i) ▸ hfin i
  have hgraph (i : Fin k) : ((hF i).2.toLp (uf i),(hL i).toLp (vg i))∈(ActualOperator.laplacian Γ hG).graph := by
    rw [ActualOperator.laplacian_graph]
    exact (hstate i).2.2.1
  choose f hf hLap using fun i => (LinearPMap.mem_graph_iff _).mp (hgraph i)
  let h := fun i => normalizedObservationL2 Γ (B i) (hB i) (hfinB i)
  have hPositive (i : Fin k) : 0<ActualPDE.surfaceArea Γ (B i) := by
    rw [hArea i]
    exact hpos i
  have hBV (i : Fin k) : tsupport (uf i) ∪ B i ⊆ V i :=
    union_subset (hstate i).2.2.2.2 (Set.image_mono (hAU i))
  have hOrth : Orthonormal ℂ h := disjoint_normalized_observations_orthonormal Γ B hB hfinB hPositive
    (fun i j hij => (hdis hij).mono (fun _ hx => hBV i (Or.inr hx)) (fun _ hx => hBV j (Or.inr hx)))
  have hDiag (i : Fin k) : inner ℂ (h i) ((hF i).2.toLp (uf i))=1 :=
    (literal_cut_observation_eq Γ (F i) (z i) (U i) (hU i) (hinj i)
      (A i) (hA i) (hAU i) (hfin i) (hB i) (hfinB i) (u i) (hu i).2 (hF i).2).trans (hobs i)
  have hKron : ∀ i j,inner ℂ (h i) (f j:ActualPDE.L2Space Γ)=if i=j then 1 else 0 := by
    intro i j
    rw [hf j]
    exact actual_kronecker_observations Γ B hB hfinB uf (fun i => (hF i).2) hDiag
      (fun i j hij => (hdis hij).mono (fun _ hx => hBV i (Or.inr hx)) (fun _ hx => hBV j (Or.inl hx))) i j
  have hResidual (i : Fin k) : ‖ActualOperator.laplacian Γ hG (f i)-(β i:ℂ) • (f i:ActualPDE.L2Space Γ)‖≤ζ := by
    rw [hLap i,hf i]
    exact (hstate i).2.2.2.1.trans_le (hres i)
  have hRaw (i : Fin k) : ((f i : ActualPDE.L2Space Γ) : ActualPDE.Surface Γ → ℂ)
      =ᵐ[ActualPDE.surfaceArea Γ] uf i := by
    rw [hf i]
    exact (hF i).2.coeFn_toLp
  exact ⟨f,hB,hfinB,hRaw,hOrth,hResidual,observation_trial_eq_id Γ h _ hKron,
    actualCuspObservation_norm_le_one Γ h hOrth,
    actual_trial_projection_errors Γ hG t hnc ht b ζ hb β hβ f hResidual,
    actual_observation_zeta_over_b Γ hG t hnc ht b ζ hb hζ β hβ f hResidual h hOrth hKron,
    fun hdim hsmall => actual_observation_injective_of_residuals Γ hG t hnc ht b ζ hb hζ β hβ f hResidual h hOrth hKron hdim hsmall⟩

/-- The original public cut-observation entry point. -/
theorem literal_cut_observation_injection {k : ℕ}
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (t b ζ : ℝ) (ht : t<1/4) (hb : 0<b) (hζ : 0≤ζ)
    (hnc : ¬IsCompact (univ : Set (ActualPDE.Surface Γ)))
    [FiniteDimensional ℂ (actualWindowSpace Γ hG t)]
    (β : Fin k → ℝ) (hβ : ∀ i,β i∈Icc b (t-b))
    (F : Fin k → Finset (Classes.Primitive Γ)) (z : Fin k → ℍ)
    (U : ∀ i,Set (ActualPDE.Surface (FiniteCut.pieceGroup Γ (F i) (z i)))) (hU : ∀ i,IsOpen (U i))
    (hinj : ∀ i,Set.InjOn (FiniteCut.ambientMap Γ (F i) (z i)) (U i))
    (hdis : Pairwise (fun i j => Disjoint
      (FiniteCut.ambientMap Γ (F i) (z i) '' U i) (FiniteCut.ambientMap Γ (F j) (z j) '' U j)))
    (A : ∀ i,Set (ActualPDE.Surface (FiniteCut.pieceGroup Γ (F i) (z i)))) (hA : ∀ i,MeasurableSet (A i))
    (hAU : ∀ i,A i ⊆ U i) (hfin : ∀ i,ActualPDE.surfaceArea (FiniteCut.pieceGroup Γ (F i) (z i)) (A i)≠⊤)
    (hpos : ∀ i,0<ActualPDE.surfaceArea (FiniteCut.pieceGroup Γ (F i) (z i)) (A i))
    (u v : ∀ i,ActualPDE.Surface (FiniteCut.pieceGroup Γ (F i) (z i)) → ℂ)
    (hu : ∀ i,ActualPDE.IsSmoothSquareIntegrable (FiniteCut.pieceGroup Γ (F i) (z i)) (u i))
    (hv : ∀ i,MemLp (v i) 2 (ActualPDE.surfaceArea (FiniteCut.pieceGroup Γ (F i) (z i))))
    (hc : ∀ i,HasCompactSupport (u i)) (hs : ∀ i,tsupport (u i) ⊆ U i)
    (hd : ∀ i w,ActualPDE.positiveHyperbolicExpression (FiniteCut.pieceGroup Γ (F i) (z i)) (u i) w=v i (OrbitSurface.projection (FiniteCut.pieceGroup Γ (F i) (z i)) w))
    (hobs : ∀ i,inner ℂ (normalizedObservationL2 (FiniteCut.pieceGroup Γ (F i) (z i)) (A i) (hA i) (hfin i)) ((hu i).2.toLp (u i))=1)
    (hres : ∀ i,‖(hv i).toLp (v i)-(β i:ℂ) • (hu i).2.toLp (u i)‖≤ζ) :
    let B := fun i => FiniteCut.ambientMap Γ (F i) (z i) '' A i
    ∃ (f : Fin k → (ActualOperator.laplacian Γ hG).domain) (hB : ∀ i,MeasurableSet (B i))
      (hfinB : ∀ i,ActualPDE.surfaceArea Γ (B i)≠⊤),
      let h := fun i => normalizedObservationL2 Γ (B i) (hB i) (hfinB i)
      Orthonormal ℂ h ∧
      (∀ i,‖ActualOperator.laplacian Γ hG (f i)-(β i:ℂ) • (f i:ActualPDE.L2Space Γ)‖≤ζ) ∧
      (actualCuspObservation Γ h).comp (actualTrialMap Γ (fun i => (f i:ActualPDE.L2Space Γ)))=
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k)) ∧
      ‖actualCuspObservation Γ h‖≤1 ∧
      (∀ i,‖actualWindowProjection Γ hG t (f i)-(f i:ActualPDE.L2Space Γ)‖≤ζ/b) ∧
      ‖((actualCuspObservation Γ h).comp (actualWindowSpace Γ hG t).subtypeL).comp
        (actualProjectedTrialMap Γ hG t (fun i => (f i:ActualPDE.L2Space Γ)))-
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k))‖≤Real.sqrt k*(ζ/b) ∧
      (Module.finrank ℂ (actualWindowSpace Γ hG t)=k → Real.sqrt k*(ζ/b)<1 →
        Function.Injective ((actualCuspObservation Γ h).comp (actualWindowSpace Γ hG t).subtypeL)) := by
  obtain ⟨f, hB, hfinB, _, hresult⟩ := literal_cut_observation_injection_transported Γ hG t b ζ ht hb hζ
    hnc β hβ F z U hU hinj hdis A hA hAU hfin hpos u v hu hv hc hs hd hobs hres
  exact ⟨f, hB, hfinB, hresult⟩

end WP.V5.Stage1.LiteralCutTransplant
