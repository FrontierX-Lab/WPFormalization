import Papers.WP.Proof.Local.AnnularSecondMoment.MixedCutObservable
import Papers.WP.Proof.Local.TwoRootOriginalNonleading.Window
import Papers.WP.Proof.Local.GlobalDisjointPairWP.Spatial

/-! Exact finite-WP formula for the marked-waist/nonannular-root cut stratum.
The two factors come from the same original physical Window. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal BigOperators

namespace WP.V5.Stage1.MixedCarrierWaist
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutSupport WP.V5.BoundedCodes WP.V5.ActualSupportFunctor WP.V5.GenuineChildCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

/-- The physical marked-waist contribution on one real ordered window.
The nonannular core and annular edge weights use the original surface. -/
def mixedWindowSum {n r : ℕ} (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
    (l : SL2Lift (sourceDeck B.surface)) (beta : Fin n ≃ ParabolicCuspClass l.group)
    (M : ℕ) (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞)
    (q : ℝ → ℝ≥0∞) {W : ℝ} (σ : Window B r W) : ℝ≥0∞ :=
  letI := source_lift_discrete B.surface l
  letI := source_lift_free B.surface l
  let D := descriptor B hc l beta σ
  let child (c : Fin D.components) := actualComponentCoreGroup B hc h l
    (nativeTuple B hc l σ) (nativeTuple_injective B hc l σ) (nativeTuple_simple B hc l σ)
    (nativeTuple_disjoint B hc l σ) beta c
  ∑ p : Fin D.components × Fin r,
    if MixedNonleadingEligible D M p.1 p.2 then
      actualFibre R j f (child p.1) * q (B.curves.length (σ.val p.2)) else 0

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  {g n r : ℕ} (D : MulticurveCutData n r) (W : ℝ)
  (beta : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group)
  (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c)) (hstable : WP.Stable g n)

section Pointwise

variable (F : ∀p : ActualPoint A hcA beta D W,
    PieceTuple (G:=G) D (actualLengths A hcA beta D W p).val)
  (p : ActualPoint A hcA beta D W)

local instance sourceLiftDiscrete : DiscreteTopology (chosenSourceLift (A.model g n p.1).surface).group :=
  source_lift_discrete (A.model g n p.1).surface _
local instance sourceLiftFree : IsCancelSMul (chosenSourceLift (A.model g n p.1).surface).group ℍ :=
  source_lift_free (A.model g n p.1).surface _

/-- The same descriptor identification transports the actual rooted
component and the marked waist with its literal original length. -/
theorem mixedCutObservable_eq_actual_window
    (hF : PointwiseReindexedFamily A hcA beta D W W0 S0 st F)
    (M : ℕ) (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f)
    (q : ℝ → ℝ≥0∞) :
    mixedCutObservable W0 S0 D st M R j f hf q (decode A hcA beta D W W0 S0 st F p) =
      mixedWindowSum (A.model g n p.1) (hcA g n p.1) (SB.regularity g n hstable p.1)
        (chosenSourceLift (A.model g n p.1).surface) (beta p.1) M R j f q p.2.val := by
  obtain ⟨a,hIdent⟩ := hF p
  let e : (Fin (actualDescriptor A hcA beta D W p).components × Fin r) ≃
      (Fin D.components × Fin r) := Equiv.prodCongr a.vertexEquiv (Equiv.refl _)
  unfold mixedCutObservable mixedWindowSum
  symm
  apply Fintype.sum_equiv e
  intro roots
  let c := roots.1
  let w := roots.2
  have h := mixedNonleadingEligible_isomorphism a M c w
  change (if MixedNonleadingEligible (actualDescriptor A hcA beta D W p) M c w then _ else 0) =
    if MixedNonleadingEligible D M (a.vertexEquiv c) w then _ else 0
  by_cases hgood : MixedNonleadingEligible (actualDescriptor A hcA beta D W p) M c w
  · rw [ite_eq_left hgood,ite_eq_left (h.mp hgood)]
    have hC := componentFibre_eq_actual_component A hcA W0 S0 D W beta st hstable p a (F p)
      c (hIdent c) R j f hf
    exact congrArg₂ (fun x y : ℝ≥0∞ => x*y) hC.symm rfl
  · rw [ite_eq_right hgood,ite_eq_right (fun h' => hgood (h.mpr h'))]

end Pointwise

/-- The entire marked-waist Window stratum in one original numerical
descriptor. Each ordered Window is classified exactly once. -/
def mixedClassifiedWindowSum (M : ℕ) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (q : ℝ → ℝ≥0∞)
    (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  ∑' σ : Window (A.model g n X) r W,
    if Nonempty ((descriptor (A.model g n X) (hcA g n X)
        (chosenSourceLift (A.model g n X).surface) (beta X) σ).Isomorphism D) then
      mixedWindowSum (A.model g n X) (hcA g n X) (SB.regularity g n hstable X)
        (chosenSourceLift (A.model g n X).surface) (beta X) M R j f q σ else 0

/-- The exact WP integration for a genuine mixed descriptor. The waist
length is one of the original physical lengths and has exactly one twist
factor even though it has two exterior half-sides. -/
theorem mixedClassifiedWindowSum_wp_formula
    (hLabels : SourceLabelsAgree A hcA beta W0 hstable)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c,D.genus c)+r+1=g+D.components)
    (M : ℕ) (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f)
    (q : ℝ → ℝ≥0∞) (hq : Measurable q) :
    Measurable (mixedClassifiedWindowSum (SB:=SB) A hcA D W beta hstable M R j f q) ∧
      Measurable (fun x : PositiveLengths r => ∫⁻Y : PieceTuple (G:=G) D x.val,
        mixedCutObservable W0 S0 D st M R j f hf q ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val) ∧
      (∫⁻X, mixedClassifiedWindowSum (SB:=SB) A hcA D W beta hstable M R j f q X
          ∂G.wpMeasure g n (fun _=>0)) =
        (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹*
          ∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W},
            (∫⁻Y : PieceTuple (G:=G) D x.val,
              mixedCutObservable W0 S0 D st M R j f hf q ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val) *
              ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
  obtain ⟨F,hF,hLaw⟩ := WP.V5.ReindexedCut.actual_genuine_child_integration
    A hcA W0 S0 D W beta st hstable hLabels h11 h20 hConnected hEuler
  have hActual : trueShapeSum A hcA beta D W W0 S0 st F
      (mixedCutObservable W0 S0 D st M R j f hf q) =
      mixedClassifiedWindowSum (SB:=SB) A hcA D W beta hstable M R j f q := by
    funext X
    unfold trueShapeSum mixedClassifiedWindowSum
    apply tsum_congr
    intro σ
    split_ifs with hσ
    · exact mixedCutObservable_eq_actual_window A hcA W0 S0 D W beta st hstable F
        ⟨X,σ,hσ⟩ hF M R j f hf q
    · rfl
  have hResult := hLaw _ (measurable_mixedCutObservable W0 S0 D st M R j f hf q hq)
    (mixedCutObservable_invariant W0 S0 D st M R j f hf q)
  rw [hActual] at hResult
  exact hResult

end WP.V5.Stage1.MixedCarrierWaist
