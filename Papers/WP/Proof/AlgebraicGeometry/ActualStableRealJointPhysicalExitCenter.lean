import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalExitSchedule

/-! A noncommuting pair has trivial projective centralizer, also at parabolic ends. -/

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


theorem no_common_center (hn : ¬Commute a b)
    {u : PSL2} (hu : u * ρ.val.hom a = ρ.val.hom a * u)
    (hv : u * ρ.val.hom b = ρ.val.hom b * u) : u = 1 := by
  let l := classicalLift (Deck Γ) (Γ).property.2
  let f := mixedFrickeNativeDeckEquiv ρ l
  obtain ⟨U,rfl⟩ := QuotientGroup.mk'_surjective _ u
  have hh (d : Deck R.val) (h : q U * ρ.val.hom d = ρ.val.hom d * q U) :
      U * (f d).val = (f d).val * U := by
    let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
    let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
    let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
    let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
    have hq : q (f d).val = ρ.val.hom d := by
      change (QuotientGroup.mk (f d).val : PSL2) = ρ.val.hom d
      rw [l.projects]
      exact congrArg Subtype.val (l.equivalence.apply_symm_apply (ρ.val.hom.rangeRestrict d))
    have ht := abs_trace_ge_two_of_signed_mem l.group (f d).val (Or.inl (f d).property)
    rw [Matrix.trace_fin_two] at ht
    have hc : tau (f d).val ≠ 0 := abs_pos.mp ((by norm_num : (0 : ℝ) < 2).trans_le ht)
    exact lift_commute hc (by rw [hq]; exact h)
  by_cases hs : U 0 0 ≠ U 1 1 ∨ U 0 1 ≠ 0 ∨ U 1 0 ≠ 0
  · apply (hn _).elim
    apply (f).injective
    rw [map_mul,map_mul]
    apply Subtype.ext
    apply Subtype.ext
    exact matrices_commute_of_common_nonscalar U.val (f a).val.val (f b).val.val hs
      (congrArg Subtype.val (hh a hu)) (congrArg Subtype.val (hh b hv))
  push Not at hs
  obtain ⟨h₀,h₁,h₂⟩ := hs
  have he := U.property
  rw [Matrix.det_fin_two,h₁,zero_mul,sub_zero,h₀,← sq] at he
  apply scalar_project (W := 1)
  simp only [inv_one,one_mul,mul_one]
  rcases sq_eq_one_iff.mp he with he|he
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h₀,h₁,h₂,he]
  right
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₀,h₁,h₂,he]

end OrderTrace
end WP.Geometry.HyperbolicGaps.Normal
