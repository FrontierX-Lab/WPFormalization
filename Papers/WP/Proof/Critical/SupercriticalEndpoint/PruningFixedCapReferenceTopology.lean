import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapWPExpectation
import Papers.WP.Proof.Local.WeilPetersson.ReferenceActualTopology

/-! The physical fixed-cuff WP moment with the reference topology
derived from its own marked source. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicModel.CompleteFiniteType

universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}
  {M : HuangBorderedModuliFamily.{u,v,w} G}
  (N : ClassicalBorderedWPSource W M) (a l : ℕ) (hs : Stable 0 (a+l+1))

local notation "k" => a+l
local notation "S₀" => W.typeData 0 (a+l+1) hs
local notation "R" => ClassicalWPTypeSource.reference S₀
local notation "P₀" => ClassicalWPTypeSource.referencePeripheral S₀
local notation "M₀" => ClassicalWPTypeSource.markingGroup S₀
local notation "D" => N.slices.typeSource 0 (a+l+1) hs

/-- The fixed positive WP cap expectation uses its intrinsically determined
finite-area genus-zero reference and an actual coherent action lift. -/
theorem original_fixed_positive_cap_away_cutoff_wp
    (U : ClassicalFixedPositivePlanarOrbitIntegration (a:=a) (l:=l) D)
    (hCap : ClosedPlanarBoundaryCapping)
    (ha : 1 ≤ a) (hl : 2 ≤ l) (L : ℝ) (hL : 0 < L)
    (d : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    let x : Fin 1 → ℝ := fun _ => L
    let L₀ := carrierBoundaryLengths k x
    let μ := G.wpMeasure 0 (a+l+1) L₀
    let test (X : G.Moduli 0 (a+l+1) L₀) :=
      let Y := M.realize 0 k 1 hs x (fun _ => hL) X
      let root := curveParam Y.model (Y.boundary.curve (Y.boundaryIndex 0)) 0
      ∑ γ ∈ Y.model.curves.short d,
        if SimpleTrace Y.model γ ∧ Y.model.curves.trace γ ⊆ intrinsicInterior Y.model ∧
          (Y.model.surface.area ((Y.model.curves.trace γ)ᶜ \
            connectedComponentIn (Y.model.curves.trace γ)ᶜ root)).toReal =
              2 * Real.pi * ((l : ℝ)-1)
        then F (Y.model.curves.length γ) else 0
    Measurable test ∧ (∫⁻ X, test X ∂(μ univ)⁻¹ • μ) =
      ∫⁻ t in Ioc 0 d, F t * ENNReal.ofReal (planarCapWPAllocationRatio G a l L t * t) := by
  let l₀ := WP.V5.Stage1.CoherentLift.classicalLift (Deck (R).val) (R).val.property.2
  let _ : DiscreteTopology l₀.group :=
    WP.V5.Stage1.CoherentLift.classicalLift_discrete (Deck (R).val) (R).val.property.2
  let _ : IsCancelSMul l₀.group ℍ :=
    WP.V5.Stage1.CoherentLift.classicalLift_free (Deck (R).val) (R).val.property.2
  let hf := (S₀).reference_lift_area_ne_top l₀
  exact actual_fixed_positive_cap_away_cutoff_wp N a l hs U l₀ hCap hf
    ((S₀).reference_lift_genus l₀ hf) ha hl L hL d F hF

end WP.V5.Stage1.PruningAttachment
