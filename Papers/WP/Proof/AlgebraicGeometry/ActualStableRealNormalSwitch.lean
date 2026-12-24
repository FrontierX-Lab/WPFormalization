import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalEdgeStable

/-! The sign of the product of three traces descends to projective pairs. -/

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

def turn (A B : SL(2, ℝ)) : ℝ := -(tau A * tau B * tau (B * A))

theorem turn_same {A B X Y : SL(2, ℝ)} (h : same A X) (k : same B Y) :
    turn A B = turn X Y := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;>
    simp only [turn,tau_neg,mul_neg,neg_mul,neg_neg]

theorem turn_conj (A B D : SL(2, ℝ)) :
    turn (D * A * D⁻¹) (D * B * D⁻¹) = turn A B := by
  have h (X : SL(2, ℝ)) : tau (D * X * D⁻¹) = tau X := by rw [tau_swap,inv_mul_cancel_left]
  unfold turn
  rw [h,h,show D * B * D⁻¹ * (D * A * D⁻¹) = D * (B * A) * D⁻¹ by group,h]

def switch (a b : PSL2) :=
  turn (QuotientGroup.mk_surjective a).choose (QuotientGroup.mk_surjective b).choose

theorem switch_proj (A B : SL(2, ℝ)) : switch (q A) (q B) = turn A B := by
  have h (D : SL(2, ℝ)) : same (QuotientGroup.mk_surjective (q D)).choose D :=
    BorderedWP.TraceCoordinates.sl_mk_eq_sign _ _ (QuotientGroup.mk_surjective (q D)).choose_spec
  exact turn_same (h A) (h B)

theorem switch_conj (a b d : PSL2) :
    switch (d * a * d⁻¹) (d * b * d⁻¹) = switch a b := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk'_surjective _ a
  obtain ⟨B,rfl⟩ := QuotientGroup.mk'_surjective _ b
  obtain ⟨D,rfl⟩ := QuotientGroup.mk'_surjective _ d
  simp only [← map_inv,← map_mul,switch_proj,turn_conj]

theorem switch_cont : Continuous (fun p : PSL2 × PSL2 => switch p.1 p.2) := by
  have h := QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center SL(2, ℝ))
  apply (h.prodMap h).continuous_comp_iff.mp
  change Continuous (fun p : SL(2, ℝ) × SL(2, ℝ) => switch (q p.1) (q p.2))
  simp only [switch_proj,turn]
  exact (((tau_cont.comp continuous_fst).mul (tau_cont.comp continuous_snd)).mul
    (tau_cont.comp (continuous_snd.mul continuous_fst))).neg

theorem turn_pos {x : ℝ} {B : SL(2, ℝ)} (hb : neighbors B x) :
    0 < turn (diagonal (-x)) B := by
  have hh : 0 < tau (diagonal (-x)) := by
    rw [tau,← Matrix.trace_fin_two,trace_diagonal]
    exact mul_pos (by norm_num) (Real.cosh_pos _)
  unfold turn
  rw [neg_pos,← slide]
  exact mul_neg_of_pos_of_neg (mul_pos hh (by linarith [hb.left])) (by linarith [hb.right])

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
