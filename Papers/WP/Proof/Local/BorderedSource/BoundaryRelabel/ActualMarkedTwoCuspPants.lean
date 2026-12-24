import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedPantsFromEscapingEnds
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCuspEscapingCircuit
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFunnelEscapingCircuit
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MixedCompletionMarkedPieces
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPositiveFunnelCompletion
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ReflectionWaistSupportingCore
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedPinchingClass
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsCatalogue.PeripheralCatalogue
import Papers.WP.Proof.Spectral.Funnel.NativeCorePI1.LiftCoreTopology

/-! Every positive prescribed waist is realized on the original cofinite
reference marking by the actual complete two-cusp funnel model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal

namespace WP.V5.BoundaryRelabelProposal

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CuspLabels WP.V5.Local.CoreMarking
open WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.CuspEscape WP.V5.Stage1 WP.V5.Stage1.NativePantsCatalogue
open WP.V5.Spectral.SchulzeExact WP.V5.Spectral.FunnelPingPongProof WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.FunnelWaistBorel WP.V5.Spectral.PrimitiveBlocks
open WP.V5.Stage1.PantsGeneratingPair WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.FunnelSmoothFamily
open WP.V5.Spectral.HeckeIndexTwoProof WP.V5.Spectral.FunnelCuffProof
open WP.V5.Spectral.MarkedTopologyProof WP.V5.Spectral.NativeCorePI1Proof WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel Axial Classification ConvexDomain WP.Geometry.HyperbolicCusps

set_option maxHeartbeats 2700000 in
-- This identifies all original end classes and the literal marked measure carrier.
/-- The actual two-cusp family supplies the original mixed marked
representation with any prescribed strictly positive waist period. -/
theorem nonempty_actual_marked_two_cusp_pants
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (D : ReferencePants R P 0)
    (s : Waist) : Nonempty (BorderedWP.MarkedRepresentation P (fun j => if j = 2 then s.val else 0)) := by
  let ξ : ℝ≥0 := ⟨s.val,s.property.le⟩
  let T := sourceParabolicAtWaist s.val s.property
  let l := literalWaistLift s
  let Γ := l.group
  let : DiscreteTopology Γ := twoParabolicSLGroup_discrete _ (source_waist_parameter_gt_two _ s.property)
  let : IsCancelSMul Γ ℍ := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two _ s.property)
  let : IsCancelSMul (Deck T) ℍ := parabolicSurfaceGroup_free _ (source_waist_parameter_gt_two _ s.property)
  let C := CoreCover.coreDomain (Deck T)
  let hfg := sourceParabolicAtWaist_fg s.val s.property
  let hnc := sourceParabolicAtWaist_noncyclic s.val s.property
  let hGeo := StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck T) l hfg hnc
  let hInv := FGCore.core_invariant (Deck T) l
  let hClosed := CoreCover.coreDomain_closed (Deck T)
  let hConv := CoreCover.coreDomain_convex (Deck T)
  obtain ⟨_,_,_,_,hCount,_⟩ := literal_positive_core_exact_topological_type s
  have hCard : Nat.card (ParabolicCuspClass Γ) = 2 := hCount
  let w := 2 * Real.cosh (s.val / 4)
  let hw := source_waist_parameter_gt_two s.val s.property
  let q : Fin 2 → primitiveParabolics Γ :=
    ![⟨originalAElement w,originalA_primitive_parabolic w hw⟩,
      ⟨originalBElement w,originalB_primitive_parabolic w hw⟩]
  let f (i : Fin 2) : ParabolicCuspClass Γ := Quotient.mk _ (q i)
  have hDiff : f 0 ≠ f 1 := literal_canonical_parabolic_cusps_distinct s
  have hInj : Function.Injective f := by
    intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hDiff he).elim
    · exact (hDiff he.symm).elim
    · rfl
  let : Finite (ParabolicCuspClass Γ) := Nat.finite_of_card_ne_zero (by rw [hCard]; decide)
  have hBij : Function.Bijective f := (Nat.bijective_iff_injective_and_card _).mpr
    ⟨hInj,(Nat.card_fin 2).trans hCard.symm⟩
  let c := Equiv.ofBijective f hBij
  obtain ⟨Q,hQ⟩ := exists_peripheralSystem_of_cusp_representatives T l 2 c q (fun _ => rfl)
  let g : Γ := originalWordEquiv ξ (markedUnitBlock true)
  have hξ : ξ ≠ 0 := fun he => s.property.ne' (congrArg Subtype.val he)
  have hg' : 2 < |Matrix.trace (g : SL(2, ℝ)).val| := by
    change 2 < |Matrix.trace ((originalWordEquiv ξ (markedUnitBlock true) : sourceGroup ξ) :
      SL(2, ℝ)).val|
    rw [originalWordEquiv_val]
    exact (markedUnitBlock_hyperbolic_iff ξ true).mpr hξ
  have hMatrix : (g : SL(2, ℝ)) = generatingWord w 1 := by
    change ((originalWordEquiv ξ (markedUnitBlock true) : sourceGroup ξ) : SL(2, ℝ)) = _
    rw [originalWordEquiv_val]
    simp [wordMatrix, markedUnitBlock, blockElement, sourceHom, sourceGenerator, generatingWord, w, ξ]
    <;> rfl
  have hLength : translationLength (g : SL(2, ℝ)) = s.val := by
    rw [hMatrix]
    exact actual_waist_length s.val s.property
  have hp (e : Γ) (m : ℕ) (hm : 2 ≤ m) (he : e ^ m = g) : False := by
    have he' := congrArg (originalWordEquiv ξ).symm he
    rw [map_pow] at he'
    exact markedUnitBlock_noPower true _ m hm (he'.trans ((originalWordEquiv ξ).symm_apply_apply _))
  have hÅ (t : ℝ) : (l.equivalence g : PSL2) • hyperbolicAxis (g : SL(2, ℝ)) hg' t =
      hyperbolicAxis (g : SL(2, ℝ)) hg' (t + translationLength (g : SL(2, ℝ))) := by
    rw [WP.V5.Task2.CriticalMoving.Joint.lift_action T l g]
    exact hyperbolicAxis_translates (g : SL(2, ℝ)) hg' t
  have hPos := translationLength_pos (g : SL(2, ℝ)) hg'
  have hIsom := isometry_hyperbolicAxis (g : SL(2, ℝ)) hg'
  have hAxis : IsAxial (l.equivalence g : PSL2) := ⟨_,hIsom,_,hPos,hÅ⟩
  have hLen : physicalLength (l.equivalence g : PSL2) = s.val :=
    (psl_period_eq_translationLength _ _ hIsom _ hPos hÅ).symm.trans hLength
  have hWall : axisSet (l.equivalence g : PSL2) ⊆ frontier C := by
    rw [← l.projects g, hMatrix]
    exact literal_waist_actual_core_frontier s
  have hFrontier : range (hyperbolicAxis (g : SL(2, ℝ)) hg') ⊆ frontier C := by
    rw [←axisSet_eq_range _ _ hIsom _ hPos hÅ]
    exact hWall
  let i : BoundaryWall C := ⟨_,conjugator (g : SL(2, ℝ)) hg',rfl,hFrontier⟩
  have hi' : range (hyperbolicAxis (g : SL(2, ℝ)) hg') = i.val := rfl
  have hCuspWaist (j : Fin 2) : ¬ pslConjugateOrInverse (l.equivalence (q j).val) (l.equivalence g) := by
    intro he
    apply parabolic_not_axial (Q.parabolic j)
    rw [hQ]
    exact axial_of_conjugateOrInverse _ _ he hAxis
  let d : Fin 3 → Γ := Fin.lastCases g (fun j => (q j).val)
  have hd₀ (j : Fin 2) : d j.castSucc = (q j).val := by simp [d]
  have hd₂ : d (Fin.last 2) = g := Fin.lastCases_last
  have hp' (j : Fin 3) (δ : Γ) (m : ℕ) (hm : 2 ≤ m) : δ ^ m ≠ d j := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · exact hp δ m hm
    · rw [hd₀]
      exact (q k).property.2.2 δ m hm
  have hDistinct : ∀ (a b : Fin 3), a ≠ b →
      ¬ pslConjugateOrInverse (l.equivalence (d a)) (l.equivalence (d b)) := by
    intro a b
    refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b
    · intro h
      exact (h rfl).elim
    · intro _ h
      rw [hd₀,hd₂] at h
      exact hCuspWaist b (pslConjugate_symm h)
    · intro _ h
      rw [hd₀,hd₂] at h
      exact hCuspWaist a h
    · intro h
      have hab : a ≠ b := fun hEq => h (congrArg Fin.castSucc hEq)
      rw [hd₀,hd₀,←hQ a,←hQ b]
      exact Q.distinct a b hab
  have hEscape (j : Fin 3) (K : Set (WP.Geometry.HyperbolicModel.OrbitSurface Γ)) (hK : IsCompact K) :
      ∃ (x : ℍ) (p : Path x (d j • x)), ∀ t,
        WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ (p t) ∉ K := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [hd₂]
      exact actual_primitive_funnel_escaping_circuit Γ C hInv hClosed hConv hGeo.2.1
        hGeo.1.choose hGeo.1.choose_spec g hg' hp i hi' K hK
    · rw [hd₀]
      exact actual_primitive_parabolic_escaping_circuit Γ (q k).val (q k).property K hK
  have hC : BorderedWP.convexCoreArea T ≠ ⊤ := by
    have hG := NativeQuotient.quotientGeometrySpecification_of_lift T l
    have hM := WP.V5.Task2.CriticalMoving.Joint.liftForward_measurePreserving T l hG
    have he := hM.measure_preimage (WP.V5.Spectral.QuotientConjugacyProof.measurableSet_convexCoreRegion T).nullMeasurableSet
    change WP.Geometry.HyperbolicModel.OrbitSurface.area Γ
      ((WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph T l) ⁻¹' BorderedWP.convexCoreRegion T) =
        area T (BorderedWP.convexCoreRegion T) at he
    rw [lift_core_preimage] at he
    change area T (BorderedWP.convexCoreRegion T) ≠ ⊤
    rw [← he]
    exact hGeo.2.2.1
  obtain ⟨H₀⟩ := reference_pants03_homeomorphic R P D
  obtain ⟨H₁⟩ := literal_positive_pants_topology s
  exact exists_marked_two_cusp_pants_of_escaping_model R T P Q l (H₀.trans H₁.symm) d hp' hDistinct
    hEscape (fun j => by rw [hd₀, hQ j]) s.val s.property hAxis hLen hWall hGeo.1 hC

universe u v w

/-- The original cofinite completion can use this actual stock at every
positive physical boundary; it requires no prior bordered WP measure. -/
theorem hasMarkedTwoCuspPants_actual
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W : ClassicalWPSource SB) :
    HasMarkedTwoCuspPants W := by
  intro s hs
  let B := W.typeData 0 3 (by decide)
  exact nonempty_actual_marked_two_cusp_pants B.reference B.referencePeripheral B.pants ⟨s,hs⟩

end WP.V5.BoundaryRelabelProposal
