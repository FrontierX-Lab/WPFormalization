import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalOrderTrace
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.PeripheralLengths

/-! The trace sign descends continuously to the actual projective group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof


namespace OrderTrace


local notation "q" => QuotientGroup.mk' (Subgroup.center (SL(2, ℝ)))

def read (a b c : PSL2) :=
  triple (QuotientGroup.mk_surjective a).choose (QuotientGroup.mk_surjective b).choose
    (QuotientGroup.mk_surjective c).choose

theorem read_proj (A B C : SL(2, ℝ)) :
    read (q A) (q B) (q C) = triple A B C := by
  have h (D : SL(2, ℝ)) : same (QuotientGroup.mk_surjective (q D)).choose D :=
    BorderedWP.TraceCoordinates.sl_mk_eq_sign _ _ (QuotientGroup.mk_surjective (q D)).choose_spec
  unfold read
  rcases h A with a|a <;> rcases h B with b|b <;> rcases h C with c|c <;>
    simp only [a,b,c,first_neg,second_neg,third_neg]

theorem read_conjugate (a b c d : PSL2) :
    read (d * a * d⁻¹) (d * b * d⁻¹) (d * c * d⁻¹) = read a b c := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk'_surjective _ a
  obtain ⟨B,rfl⟩ := QuotientGroup.mk'_surjective _ b
  obtain ⟨C,rfl⟩ := QuotientGroup.mk'_surjective _ c
  obtain ⟨D,rfl⟩ := QuotientGroup.mk'_surjective _ d
  simp only [← map_inv, ← map_mul, read_proj, conjugate]

theorem tau_cont : Continuous tau := by
  rw [show tau = fun A : SL(2, ℝ) => Matrix.trace A.val from
      funext fun _ => (Matrix.trace_fin_two _).symm]
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.matrix_trace

theorem read_cont : Continuous (fun x : PSL2 × PSL2 × PSL2 => read x.1 x.2.1 x.2.2) := by
  have h := QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center SL(2, ℝ))
  apply (h.prodMap (h.prodMap h)).continuous_comp_iff.mp
  change Continuous (fun x : SL(2, ℝ) × SL(2, ℝ) × SL(2, ℝ) =>
    read (q x.1) (q x.2.1) (q x.2.2))
  simp only [read_proj, triple, bracket]
  repeat' first | apply Continuous.mul | apply Continuous.sub | apply tau_cont.comp
  all_goals fun_prop

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
