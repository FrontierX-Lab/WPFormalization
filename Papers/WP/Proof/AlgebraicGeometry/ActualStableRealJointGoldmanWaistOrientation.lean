import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanWaistTrace

/-! An absolute-trace descent fixes the HNN sign without choosing an oriented lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates

local notation "SL₂" => SL(2, ℝ)
local notation "tr" A:max => Matrix.trace (Subtype.val (A : SL(2, ℝ)))

theorem no_conjugate_cusp (Γ : Subgroup SL₂) [IsCancelSMul Γ ℍ] (A B : SL₂)
    (hA : A ∈ Γ) (hB : B ∈ Γ) (ha : 2 < |tr A|) :
    |tr(A * B * A * B⁻¹)| ≠ 2 := by
  intro h
  let S := {r : ℝ | ∃ C : SL₂, C ∈ Γ ∧ |tr(A * C * A * C⁻¹)| = 2 ∧ r = |tr C|}
  have hs : S.Nonempty := ⟨_, B, hB, h, rfl⟩
  have hl : ∀ r ∈ S, 2 ≤ r := by
    rintro _ ⟨C, hc, _, rfl⟩
    exact FreeLoops.abs_trace_ge_two Γ ⟨C, hc⟩
  have hb : BddBelow S := ⟨2, hl⟩
  have hm : 0 < sInf S := lt_of_lt_of_le (by norm_num) (le_csInf hs hl)
  have hk : sInf S < |tr A| * sInf S / 2 := by
    linarith only [mul_lt_mul_of_pos_right ha hm]
  obtain ⟨x, hx, hx'⟩ := exists_lt_of_csInf_lt hs hk
  have ht := hl x hx
  obtain ⟨C, hc, he, rfl⟩ := hx
  obtain ⟨y, hy, hle⟩ : ∃ y ∈ S, |tr A| * y ≤ 2 * |tr C| := by
    rcases mark_smaller A C ht he with he' | he'
    · refine ⟨_, ⟨C * A, Γ.mul_mem hc hA, ?_, ?_⟩, he'⟩
      · rwa [show A * (C * A) * A * (C * A)⁻¹ = A * C * A * C⁻¹ by group]
      exact congrArg abs (Matrix.trace_mul_comm A.val C.val)
    refine ⟨_, ⟨C * A⁻¹, Γ.mul_mem hc (Γ.inv_mem hA), ?_, ?_⟩, he'⟩
    · rwa [show A * (C * A⁻¹) * A * (C * A⁻¹)⁻¹ = A * C * A * C⁻¹ by group]
    rw [show C * A⁻¹ = (A * C⁻¹)⁻¹ by group, trace_inv]
  have hs' := mul_le_mul_of_nonneg_left (csInf_le hb hy) (abs_nonneg (tr A))
  linarith only [hs', hle, hx']

open WP.V5.Local.BorderedSource WP.V5.Stage1.CoherentLift

theorem waist_no_reverse {Γ : SurfaceGroup} (a : PSLAxis Γ) (d : Deck Γ) :
    ¬IsParabolicPSL ((a.deck⁻¹ * d * a.deck⁻¹ * d⁻¹ : Deck Γ) : PSL2) := by
  intro hp
  let l := classicalLift (Deck Γ) Γ.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck Γ) Γ.property.2
  let f := l.group.subtype.comp l.equivalence.symm.toMonoidHom
  have hf (x : Deck Γ) : (QuotientGroup.mk (f x) : PSL2) = (x : PSL2) :=
    (l.projects _).trans (congrArg Subtype.val (l.equivalence.apply_symm_apply x))
  have hA : 2 < |tr(f a.deck)| := by
    rw [← isAxial_mk_iff, hf]
    exact ⟨a.axis, a.isometry, a.period, a.period_pos, a.translates⟩
  rw [← hf, map_mul, map_mul, map_mul, map_inv, map_inv] at hp
  exact no_conjugate_cusp l.group (f a.deck)⁻¹ (f d)
    (l.group.inv_mem (l.equivalence.symm a.deck).property)
    (l.equivalence.symm d).property (by rwa [trace_inv]) (parabolic_abs_trace _ hp)

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
