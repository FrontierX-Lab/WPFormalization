import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalMatrixCenter

/-! No nonidentity projective isometry centralizes a signed pair of gap words. -/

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

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : MarkedRepresentation P L)

local notation "Γ" => markedImage ρ
local notation "C" => coreDomain (Deck (Γ))
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.CoreSL WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped ENNReal

variable (l : SL2Lift (Deck (markedImage ρ)))
local notation "hG" => core_invariant (Deck (Γ)) l
open WP.Geometry.HyperbolicCollar
local notation "δ" => mixedFrickeNativeDeckEquiv ρ l
open WP.V5.Local.Statements
variable (hL : ∀ i, 0 < L i) (i : Fin n)
open WP.V5.GenuineChildCut


open WP.V5.Local.FullWordCut

namespace OrderTrace

variable {g : ℕ} {D : ReferencePants R P g} (F : BorderedWP.ClassicalFNCoordinates D L)

variable (o : ℍ) (ho : o ∈ interior (coreDomain (Deck (BorderedWP.markedImage ρ))))

variable {a b c : Deck R.val}

variable {A B : BoundaryWall (coreDomain (Deck (BorderedWP.markedImage ρ)))}

local notation "q" => QuotientGroup.mk' (Subgroup.center (SL(2, ℝ)))

theorem scalar_project {U W : SL(2, ℝ)} (h : same (W⁻¹ * U * W) 1) : q U = 1 := by
  have hh : q (W⁻¹ * U * W) = 1 := by
    change (QuotientGroup.mk (W⁻¹ * U * W) : PSL2) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    apply Subgroup.mem_center_iff.mpr
    intro B
    rcases h with e|e <;> simp only [e,neg_mul,mul_neg,one_mul,mul_one]
  rw [map_mul,map_mul,map_inv] at hh
  calc
    q U = q W * ((q W)⁻¹ * q U * q W) * (q W)⁻¹ := by group
    _ = 1 := by rw [hh,mul_one,mul_inv_cancel]

theorem lift_commute_at {u : PSL2} {d : Deck R.val} (h : u * ρ.val.hom d = ρ.val.hom d * u)
    {U : SL(2, ℝ)} (hu : q U = u) :
    ((wallFrame C o ho A)⁻¹ * U * wallFrame C o ho A) * matrix o ho A (δ d) =
      matrix o ho A (δ d) * ((wallFrame C o ho A)⁻¹ * U * wallFrame C o ho A) := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  have hq : q (δ d).val = ρ.val.hom d := by
    change (QuotientGroup.mk (δ d).val : PSL2) = ρ.val.hom d
    rw [l.projects]
    exact congrArg Subtype.val (l.equivalence.apply_symm_apply (ρ.val.hom.rangeRestrict d))
  have ht := abs_trace_ge_two_of_signed_mem l.group (δ d).val (Or.inl (δ d).property)
  rw [Matrix.trace_fin_two] at ht
  have hc : tau (δ d).val ≠ 0 := abs_pos.mp ((by norm_num : (0 : ℝ) < 2).trans_le ht)
  have he := lift_commute (D := U) hc (by rw [hu,hq]; exact h)
  let W := wallFrame C o ho A
  have hm (X Y : SL(2, ℝ)) : W⁻¹ * X * W * (W⁻¹ * Y * W) = W⁻¹ * (X * Y) * W := by group
  unfold matrix
  rw [hm,hm,he]

theorem pair_center (hA : Negative o ho A (δ a)) (hB : A ≠ move hG (δ b) A)
    {u : PSL2} (hu : u * ρ.val.hom a = ρ.val.hom a * u)
    (hv : u * ρ.val.hom b = ρ.val.hom b * u) : u = 1 := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  obtain ⟨x,hx,ha⟩ := hA
  obtain ⟨B,hb,hb'⟩ := matrix_aligned hG o ho A (coreDomain_closed _)
    (coreDomain_convex _) (actual_boundary ρ) hx (δ b) hB
  obtain ⟨U,rfl⟩ := QuotientGroup.mk'_surjective _ u
  have hu' := centralizes_same ha (lift_commute_at ρ l o ho (A := A) hu rfl)
  have hv' := centralizes_same hb (lift_commute_at ρ l o ho (A := A) hv rfl)
  exact scalar_project (scalar_center (neg_ne_zero.mpr hx.1.ne') hb' hu' hv')

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
