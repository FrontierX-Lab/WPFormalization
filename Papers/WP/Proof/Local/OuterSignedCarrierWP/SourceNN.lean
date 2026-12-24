import Papers.WP.Proof.Local.OuterSignedCarrierWP.Event
import Papers.WP.Proof.Local.ActualCutRootWP.WP
import Papers.WP.Proof.Local.ActualSignedCarrierExpansion.FiniteSigned

/-! The literal original NN frame integral and its actual finite cut
expansion. Supporting completions and native selections occur only in the
proof of the comparison. The source function itself is not a chosen cut. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.OuterSigned
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.FixedTuple WP.V5.Local.CarrierPartition WP.V5.Local.CarrierIntegrability
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FinitePrimitive
open WP.V5.NativeRootBudget WP.V5.RootedWindows WP.V5.CutRootWP

def sourceNN (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
    (h:DeckRegularity B.surface) (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻fr,quotientTupleSum (sourceGroup B.surface h) R j (nonannularEvent B hc h j)
    (nonannularEvent_invariant B hc h j) f fr ∂frameMeasure (sourceGroup B.surface h)

/-- The primitive cap is chosen before the actual source, arity and test.
This uses actual finite source area, not coarea of a cut-group cover. -/
theorem sourceNN_uniform_bound (R:ℝ) (hR:0≤R) :
    ∃M:ℕ,∀(B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)
      (h:DeckRegularity B.surface)(_l:SL2Lift (sourceDeck B.surface))(j:ℕ)
      (f:(Fin j→PSL2)→ℝ≥0∞)(C:ℝ≥0∞),(∀a,f a≤C)→
      sourceNN B hc h R j f≤(M:ℝ≥0∞)^j*C*B.surface.area univ := by
  obtain ⟨M,hM⟩:=uniform_tupleSum_bound R hR
  refine ⟨M,?_⟩
  intro B hc h l j f C hf
  have hpt(fr:FrameBundle (sourceGroup B.surface h)):
      quotientTupleSum (sourceGroup B.surface h) R j (nonannularEvent B hc h j)
        (nonannularEvent_invariant B hc h j) f fr≤(M:ℝ≥0∞)^j*C:=by
    induction fr using Quotient.inductionOn with
    | h x=>exact hM _ j _ f C hf x
  unfold sourceNN
  calc
    _≤∫⁻_fr,(M:ℝ≥0∞)^j*C ∂frameMeasure (sourceGroup B.surface h):=lintegral_mono hpt
    _= _:=by rw [lintegral_const,source_frame_mass_eq B.surface hc h l]

theorem sourceNN_finite (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)
    (h:DeckRegularity B.surface)(l:SL2Lift (sourceDeck B.surface))
    (R:ℝ)(hR:0≤R)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(C:ℝ≥0∞)
    (hC:C≠⊤)(hf:∀a,f a≤C) : sourceNN B hc h R j f≠⊤ := by
  obtain ⟨M,hM⟩:=sourceNN_uniform_bound R hR
  apply ne_top_of_le_ne_top _ (hM B hc h l j f C hf)
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hC) B.surface.finite_area

variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
  {SB:SourceBundle A hcA}{g n:ℕ}
  (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃WP.Geometry.HyperbolicCusps.ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group)
  (hg:WP.Stable g n)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
  (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)

include hR hj hf in
/-- The original source integral, for each WP point, is exactly the
finite actual ordered-root sum. The edge box is produced internally by
the true tuple perimeter bound; no conditional length support is assumed. -/
theorem sourceNN_eq_actual_cuts (X:G.Moduli g n (fun _=>0)) :
    sourceNN (A.model g n X) (hcA g n X) (SB.regularity g n hg X) R j f=
      ∑r∈Finset.range (rootCap R j+3),(r.factorial:ℝ≥0∞)⁻¹*
        actualOrderedRootSum (SB:=SB) A hcA beta hg
          (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) (r:=r) R j f X := by
  let B:=A.model g n X
  let hc:=hcA g n X
  let h:=SB.regularity g n hg X
  let l:=chosenSourceLift B.surface
  let SP:=originalSupportingPieces B hc l
  have he:=nonannularEvent_eq_physical B hc h SP j hj
  calc
    _=(∫⁻fr,quotientTupleSum (sourceGroup B.surface h) R j
        (nonannularPrimitiveTupleSubset B hc h SP j)
        (nonannularPrimitiveTupleSubset_invariant B hc h SP j) f fr
          ∂frameMeasure (sourceGroup B.surface h)):=by
      apply lintegral_congr
      intro fr
      induction fr using Quotient.inductionOn with
      | h x=>
        change tupleSum (sourceGroup B.surface h) R j (nonannularEvent B hc h j) f x=_
        rw [he]
        rfl
    _= _ :=(nonannular_carrier_integral_partition B hc h SP R j f hf).trans
      (original_carriers_eq_finite_ordered_roots B hc h l (beta X) R j f SP hR hf)

end WP.V5.OuterSigned
