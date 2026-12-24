import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingPlacedRecursion
import Papers.WP.Proof.Local.GenuineCutModuli.MeasuredCutProductChart

/-! One and two positive lengths as measurable coordinates with their actual measures. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements






open scoped UpperHalfPlane
variable {S : Fixed}

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {r : ℕ}

structure LengthView (μ : Measure E) (r : ℕ) where
  read : PositiveLengths r → E
  embedded : MeasurableEmbedding read
  preserves : MeasurePreserving read positiveLengthMeasure μ

namespace LengthView

def fromEquiv {ν : Measure E} (e : (Fin r → ℝ) ≃ᵐ E)
    (he : MeasurePreserving e volume ν) (s : Set E)
    (hs : {x : Fin r → ℝ | ∀ i, 0 < x i} = e ⁻¹' s) : LengthView (ν.restrict s) r := by
  have hm : MeasurableSet {x : Fin r → ℝ | ∀ i, 0 < x i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter (fun _ => measurableSet_lt measurable_const (measurable_pi_apply _))
  refine ⟨e ∘ Subtype.val,e.measurableEmbedding.comp (MeasurableEmbedding.subtype_coe hm),
    e.measurable.comp measurable_subtype_coe,?_⟩
  have hh : positiveLengthMeasure.map (Subtype.val : PositiveLengths r → (Fin r → ℝ)) =
      volume.restrict {x : Fin r → ℝ | ∀ i, 0 < x i} := map_comap_subtype_coe hm volume
  rw [← Measure.map_map e.measurable measurable_subtype_coe,hh,hs,← e.restrict_map,he.map_eq]

def one : LengthView ray 1 := fromEquiv (MeasurableEquiv.funUnique (Fin 1) ℝ)
    (volume_preserving_funUnique _ _) (Ioi 0) (by
      ext x
      constructor
      · exact fun h => h 0
      intro h j
      rw [Subsingleton.elim j 0]
      exact h)

def two : LengthView quadrant 2 := by
  have hh : quadrant = (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ Ioi 0) :=
    Measure.prod_restrict _ _
  let v := fromEquiv MeasurableEquiv.finTwoArrow (volume_preserving_finTwoArrow ℝ)
    (Ioi 0 ×ˢ Ioi 0) (by
      ext x
      constructor
      · exact fun h => ⟨h 0,h 1⟩
      intro h j
      fin_cases j
      · exact h.1
      exact h.2)
  exact ⟨v.read,v.embedded,by rw [hh]; exact v.preserves⟩

variable (V : LengthView μ r)

private theorem lengths_nonempty (r : ℕ) : Nonempty (PositiveLengths r) :=
  ⟨⟨fun _ => 1,fun _ => zero_lt_one⟩⟩

def put : E → PositiveLengths r :=
  let _ := lengths_nonempty r
  V.embedded.invFun

theorem put_read (x : PositiveLengths r) : V.put (V.read x) = x := by
  let _ := lengths_nonempty r
  exact V.embedded.leftInverse_invFun _

theorem put_preserving : MeasurePreserving V.put μ positiveLengthMeasure := by
  let _ := lengths_nonempty r
  refine ⟨V.embedded.measurable_invFun,?_⟩
  refine (congrArg (Measure.map V.put) V.preserves.map_eq.symm).trans ?_
  rw [Measure.map_map (show Measurable V.put from V.embedded.measurable_invFun)
    V.embedded.measurable]
  exact (Measure.map_congr (Eventually.of_forall fun x => V.put_read x)).trans Measure.map_id

theorem read_put : ∀ᵐ t ∂μ, V.read (V.put t) = t :=
  by
    have h : ∀ᵐ t ∂(positiveLengthMeasure.map V.read), V.read (V.put t) = t :=
      V.embedded.ae_map_iff.mpr (Eventually.of_forall fun x => congrArg V.read (V.put_read x))
    rwa [V.preserves.map_eq] at h

end LengthView

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
