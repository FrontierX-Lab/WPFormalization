import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingPhysicalAtlas

/-! The removed three-holed sphere contributes its single FN point with mass one. -/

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


def origin (g n : ℕ) : PositiveFNDomain g n :=
  ⟨(fun _ => 1,fun _ => 0),fun _ => zero_lt_one⟩

theorem coordinate_sigma (g n : ℕ) : SigmaFinite (positiveCoordinateMeasure g n) :=
  SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable
    (by rw [positiveCoordinateMeasure_map]; infer_instance)

theorem pants_atom : positiveCoordinateMeasure 0 3 = Measure.dirac (origin 0 3) := by
  let I := Fin (pantsDimension 0 3)
  let : IsEmpty I := by
    change IsEmpty (Fin (pantsDimension 0 3))
    rw [show pantsDimension 0 3 = 0 by decide]
    infer_instance
  have hm : (volume : Measure (I → ℝ)) univ = 1 := by
    rw [volume_pi, Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty]
  have hv : (volume : Measure (FNCoordinateSpace 0 3)) univ = 1 := by
    change ((volume : Measure (I → ℝ)).prod (volume : Measure (I → ℝ))) univ = 1
    rw [← univ_prod_univ, Measure.prod_prod, hm, one_mul]
  have he : fnPositiveCone 0 3 = univ := eq_univ_of_forall fun _ i => isEmptyElim i
  have h := congrArg (fun μ : Measure (FNCoordinateSpace 0 3) => μ univ)
    (positiveCoordinateMeasure_map 0 3)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at h
  have mass : positiveCoordinateMeasure 0 3 univ = 1 := h.trans
    (by rw [he,Measure.restrict_univ,hv])
  have hh (a b : PositiveFNDomain 0 3) : a = b := by
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> exact isEmptyElim i
  ext s hs
  rcases s.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · simp
  rw [show s = univ from eq_univ_of_forall (fun b => hh a b ▸ ha),mass,measure_univ]

def coordinateCast {g n a b : ℕ} (hg : g = a) (hn : n = b) :
    PositiveFNDomain g n ≃ᵐ PositiveFNDomain a b := by
  subst a b
  exact MeasurableEquiv.refl _

theorem coordinate_heq {g n a b : ℕ} (hg : g = a) (hn : n = b) :
    MeasurePreserving (coordinateCast hg hn) (positiveCoordinateMeasure g n)
      (positiveCoordinateMeasure a b) := by
  subst a b
  exact MeasurePreserving.id _

theorem coordinate_marked (S : Fixed) {a b : ℕ} (hg : S.g = a) (hn : S.n = b) :
    MeasurePreserving (fun y => coordinateCast hg hn (S.F.chart y)) S.μ
      (positiveCoordinateMeasure a b) := by
  have h : MeasurePreserving S.F.chart.symm (positiveCoordinateMeasure S.g S.n) S.μ :=
    ⟨S.F.chart.symm.continuous.measurable,rfl⟩
  exact (coordinate_heq hg hn).comp
    (MeasurePreserving.symm S.F.chart.symm.toMeasurableEquiv h)

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
