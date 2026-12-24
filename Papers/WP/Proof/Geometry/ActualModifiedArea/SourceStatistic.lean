import Papers.WP.Proof.Geometry.ActualModifiedArea.PositiveArea
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Simple
import Papers.WP.Proof.Geometry.ActualFilledWeightArea.Whole
import Papers.WP.Proof.RandomGeometry.SphereAnnularFirstMean.InverseLength

/-! Actual closed-sphere area and the selected collars in (N.4).
The selected source primitive classes and WP simple curves are identified
before taking any expectation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups BigOperators ENNReal

universe u v w z

namespace WP.V5.Spectral.ModifiedArea
open WP.External WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral.ShortCollarSelection WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.PrimitiveTransport WP.Geometry.HyperbolicThin
open WP.V5.AnnularMean WP.V5.Stage1.SphereMean
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.FilledWeightArea
open WP.V5.Geometry.ConformalNormal WP.V5.Local.BorderedSource
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Task2.CriticalMoving.Joint
open WP.External.ShortFillingGeometry WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) {g n : ℕ} (hs : WP.Stable g n)
  (X : G.Moduli g n (fun _ => 0))

/-- The same actual source cusp model, with its fixed lift and cusp labels. -/
private abbrev sourceModel := (W.typeData g n hs).sourceCusps X

local instance : DiscreteTopology (sourceModel W hs X).lift.group :=
  (sourceModel W hs X).discrete

local instance : IsCancelSMul (sourceModel W hs X).lift.group ℍ :=
  (sourceModel W hs X).free

local instance : MeasurableSpace (FilledPoint (sourceModel W hs X).lift.group) := borel _

local instance : BorelSpace (FilledPoint (sourceModel W hs X).lift.group) := ⟨rfl⟩

/-- The same physical primitive geodesic correspondence transports the
entire fixed-cutoff catalogue. Every short class is simple by the already
proved half-unit criterion. -/
theorem sourceShortClasses_weighted_sum {M : Type*} [AddCommMonoid M] (q : ℝ → M) :
    (∑ c ∈ sourceShortClasses (sourceModel W hs X),
      q (Classes.length (sourceModel W hs X).lift.group c)) =
      actualSimpleSum (A.model g n X) collarDelta q := by
  let B := A.model g n X
  let l := (sourceModel W hs X).lift
  let e := primitiveEquiv B.surface (hc g n X) B.curves l
  have hlen (γ : B.curves.Primitive) : Classes.length l.group (e γ) = B.curves.length γ :=
    primitiveEquiv_length B.surface (hc g n X) B.curves l γ
  have hmap : (actualSimpleFamily B collarDelta).map e.toEmbedding =
      sourceShortClasses (sourceModel W hs X) := by
    ext c
    rw [Finset.mem_map,mem_allShortClasses]
    constructor
    · rintro ⟨γ,hγ,rfl⟩
      rw [Equiv.toEmbedding_apply,hlen]
      exact ((mem_actualSimpleFamily B collarDelta γ).mp hγ).1
    · intro hc'
      let γ := e.symm c
      have he : e γ = c := e.apply_symm_apply c
      have hγ : B.curves.length γ ≤ collarDelta := by rwa [←hlen,he]
      have hsimple : SimpleTrace B γ := by
        apply (primitiveEquiv_simpleTrace_iff B (hc g n X) l γ).mpr
        change Set.InjOn (OrbitSurface.projection l.group ∘
          (Classes.representative l.group (e γ)).axis) (Ico 0 (Classes.length l.group (e γ)))
        rw [he]
        exact raw_short_axis_injOn l.group (Classes.representative l.group c)
          (hc'.trans_lt collarDelta_lt_half)
      exact ⟨γ,(mem_actualSimpleFamily B collarDelta γ).mpr ⟨hγ,hsimple⟩,he⟩
  rw [←hmap,Finset.sum_map]
  unfold actualSimpleSum
  exact Finset.sum_congr rfl (fun γ _ => congrArg q (hlen γ))

/-- Total area of the constructed smooth metric on the original filled
surface, with all caps and selected collar modifications. -/
def wpModifiedArea : ℝ≥0∞ :=
  areaMeasure (actualWeight (sourceModel W hs X)) univ

lemma wpModifiedArea_eq :
    wpModifiedArea W hs X = filledModifiedMeasure (sourceModel W hs X) univ := by
  unfold wpModifiedArea
  rw [actual_weight_area_eq_modified_measure]

theorem wp_modified_area_lower :
    ENNReal.ofReal (capLowerMass * n) ≤ wpModifiedArea W hs X := by
  rw [wpModifiedArea_eq]
  exact modified_area_lower_cusps (sourceModel W hs X)

theorem source_lift_total_area :
    OrbitSurface.area (sourceModel W hs X).lift.group univ =
      ENNReal.ofReal (2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ))) := by
  have h := liftForward_measurePreserving (SB.group g n hs X)
    (sourceModel W hs X).lift (SB.geometry g n hs X)
  have he := h.measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ] at he
  exact he.trans (SB.actualArea g n hs X)

/-- The actual smooth filled area in (N.4) on the same WP moduli point,
bounded by its actual Gauss–Bonnet area and the same inverse-length sum. -/
theorem wp_modified_area_upper :
    wpModifiedArea W hs X ≤ ENNReal.ofReal (2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ))) +
      ENNReal.ofReal ((100 * collarB^2) *
        actualSimpleSum (A.model g n X) collarDelta (fun L => L⁻¹)) := by
  rw [wpModifiedArea_eq]
  exact (modified_area_upper (sourceModel W hs X)).trans_eq (by
    rw [source_lift_total_area,sourceShortClasses_weighted_sum])

end WP.V5.Spectral.ModifiedArea
