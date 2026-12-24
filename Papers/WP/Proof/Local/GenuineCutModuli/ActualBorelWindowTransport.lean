import Papers.WP.Proof.Local.GenuineCutModuli.ActualStarNativeReadout

/-! Simultaneous measurable original words for one prescribed reference tuple. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true

open Set Function Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreMarking
open WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  {g n r : ℕ} (hg : Stable g n)

local notation "S" => W₀.typeData g n hg
local notation "R" => (S).reference.val
local notation "P" => (S).referencePeripheral
local notation "M" => (S).markingGroup
local notation "K" => MappingClass P M
local notation "L[" X "]" => chosenSourceLift (A.model g n X).surface
local instance borelTransportDiscrete (X : G.Moduli g n (fun _ => 0)) :
    DiscreteTopology (L[X]).group := source_lift_discrete (A.model g n X).surface (L[X])
local instance borelTransportFree (X : G.Moduli g n (fun _ => 0)) :
    IsCancelSMul (L[X]).group ℍ := source_lift_free (A.model g n X).surface (L[X])
local instance borelTransportAction : MulAction K (MarkedClass P) :=
  (S).markingAction.action

variable (l : SL2Lift (Deck (W₀.typeData g n hg).reference.val))
  [referenceDiscrete : DiscreteTopology l.group] [referenceFree : IsCancelSMul l.group ℍ]
  (a : Fin r → PSLAxis (W₀.typeData g n hg).reference.val)
  (ha : IsSimpleCut (W₀.typeData g n hg).reference.val a)

local notation "D₀" => cutData l.group (prescribedNativeTuple R l a)
  (prescribedNativeTuple_simple_disjoint R l a ha).1
  (prescribedNativeTuple_simple_disjoint R l a ha).2.1
  (prescribedNativeTuple_simple_disjoint R l a ha).2.2
  (actual_reference_native_finite_area (S).reference l) (peripheralCuspClassEquiv R l P)


set_option maxHeartbeats 1850000 in
-- The marked point and its based source holonomy are read through the same automorphism.
theorem exists_actual_borel_window
    (β : ∀ X : G.Moduli g n (fun _ => (0 : ℝ)), Fin n ≃ ParabolicCuspClass
      (@SL2Lift.group (sourceDeck (A.model g n X).surface)
        (chosenSourceLift (A.model g n X).surface)))
    (D : MulticurveCutData n r) (changeShape : (D₀).Isomorphism D)
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) (fun X => β X) W₀ hg)
    (σ : G.Moduli g n (fun _ => 0) → FN.MarkedRepresentation P) (hσ : Measurable σ)
    (h : ∀ q, (S).moduli (FN.toUnmarkedClass (σ q)) = q ∧
      ∃ d : Deck R ≃* Deck (SB.group g n hg q), (∀ u, (d u : PSL2) = (σ q).val.hom u) ∧
        ∀ j, d ((P).generator j) = (((S).sourceCusps q).peripheral.generator j)) :
    ∃ (width : MarkedClass P → ℝ)
      (p : ∀ z, ActualPoint A hc β D (width z))
      (U : ∀ z, OriginalMarkedWindowTransport A hc W₀ hg β D (width z) (p z) a),
      (∀ z, FN.toMarkedClass (U z).marked = z ∧ (p z).1 = (S).q z) ∧
      ∀ i, Measurable (fun z => ((U z).axes i).deck.val) := by
  classical
  obtain ⟨η,hη,hh⟩ := marked_borel_ambient_words hg W₀ σ hσ h
  have get (z : MarkedClass P) :
      ∃ (W : ℝ) (p : ActualPoint A hc β D W)
        (U : OriginalMarkedWindowTransport A hc W₀ hg β D W p a),
        (FN.toMarkedClass U.marked = z ∧ p.1 = (S).q z) ∧
          ∀ i, (U.axes i).deck.val = (η z (a i).deck).val := by
    obtain ⟨ρ,H₀,hρ,hOrient,hRead,hAct,hAx,hPeriph⟩ := hh z
    let X := (S).q z
    let d := η z
    have hX : (S).moduli (FN.toUnmarkedClass ρ) = X := congrArg (S).q hρ
    let W' := ∑ i : Fin r, |physicalLength (ρ.val.hom (a i).deck)|
    have hBound (i : Fin r) : physicalLength (ρ.val.hom (a i).deck) ≤ W' :=
      (le_abs_self _).trans (Finset.single_le_sum
        (f := fun j : Fin r => |physicalLength (ρ.val.hom (a j).deck)|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    have hMetric (e : Deck R) : physicalLength (d e : PSL2) = physicalLength (ρ.val.hom e) := by
      rw [show (d e : PSL2) = _ from hRead e]
    obtain ⟨a',ha',ω,hAxes,hTuple,_⟩ :=
      exists_original_ambient_fixed_reference_window A hc W₀ hg X ρ
      a ha d H₀ hAct hAx hMetric hBound
    obtain ⟨I⟩ := nonempty_original_ambient_native_descriptor_isomorphism A hc W₀ hg X β hLabels
      l a ha a' ha' d hAxes H₀ hOrient hAct hPeriph
    have hD := original_ambient_descriptor_eq_of_nativeTuple A hc hg X β ω a' ha' hTuple
    let p : ActualPoint A hc β D W' := ⟨X,ω,⟨Eq.rec (motive := fun D' _ => D'.Isomorphism D)
      (I.symm.trans changeShape) hD.symm⟩⟩
    let T : OriginalMarkedWindowTransport A hc W₀ hg β D W' p a :=
      ⟨a',ha',hTuple,1,d,H₀,hOrient,hAct,hAxes,hPeriph,ρ,
          fun u => by simpa only [one_mul,inv_one,mul_one] using hRead u⟩
    exact ⟨W',p,T,⟨hρ,rfl⟩,fun i => congrArg Subtype.val (hAxes i)⟩
  choose w p U hp he using get
  refine ⟨w,p,U,hp,?_⟩
  intro i
  exact (funext (fun z => he z i)).symm ▸ hη (a i).deck

end WP.V5.GenuineChildCut
