import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalOriented

/-! Projective orientation of a marked pair and continuity in the representation. -/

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


open WP.Geometry.HyperbolicCollar
open Real



local notation "q" => QuotientGroup.mk' (Subgroup.center (SL(2, ℝ)))

def flag (a b : PSL2) :=
  directed (QuotientGroup.mk_surjective a).choose (QuotientGroup.mk_surjective b).choose

theorem flag_proj (A B : SL(2, ℝ)) : flag (q A) (q B) = directed A B := by
  have h (D : SL(2, ℝ)) : same (QuotientGroup.mk_surjective (q D)).choose D :=
    BorderedWP.TraceCoordinates.sl_mk_eq_sign _ _ (QuotientGroup.mk_surjective (q D)).choose_spec
  exact directed_same (h A) (h B)

theorem flag_cont : Continuous (fun p : PSL2 × PSL2 => flag p.1 p.2) := by
  have h := QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center SL(2, ℝ))
  apply (h.prodMap h).continuous_comp_iff.mp
  change Continuous (fun p : SL(2, ℝ) × SL(2, ℝ) => flag (q p.1) (q p.2))
  simp only [flag_proj,directed]
  apply Continuous.mul (tau_cont.comp continuous_snd)
  have hc : Continuous (fun A : SL(2, ℝ) => A 0 1) :=
    (continuous_apply 1).comp ((continuous_apply 0).comp
      Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous)
  repeat' first | apply Continuous.sub | apply Continuous.const_mul | apply hc.comp
  all_goals fun_prop

theorem flag_inv (a b : PSL2) : flag a b⁻¹ = -flag a b := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk'_surjective _ a
  obtain ⟨B,rfl⟩ := QuotientGroup.mk'_surjective _ b
  rw [← map_inv, flag_proj,flag_proj,directed_inv]

theorem directed_conj {A B X Y W : SL(2, ℝ)}
    (ha : same (W⁻¹ * A * W) X) (hb : same (W⁻¹ * B * W) Y) (D : SL(2, ℝ)) :
    directed (D * A * D⁻¹) (D * B * D⁻¹) =
      directed (D * W * X * (D * W)⁻¹) (D * W * Y * (D * W)⁻¹) := by
  have h (Z : SL(2, ℝ)) :
      D * W * (W⁻¹ * Z * W) * (D * W)⁻¹ = D * Z * D⁻¹ := by group
  have hd : same (D * W) (D * W) := Or.inl rfl
  rw [← h A,← h B]
  exact directed_same ((hd.mul ha).mul hd.inv) ((hd.mul hb).mul hd.inv)

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
