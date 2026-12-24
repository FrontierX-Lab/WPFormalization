import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanGauge

/-! Compare actual moving marked representatives modulo infinitesimal conjugation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Goldman



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)


open WP.V5.Local.BorderedWP
variable (Q : Pair P L)

theorem centralizer (y : X₀) (a : PSL2) (ha : ∀ b, (Q.normalizedRep y).val.hom b =
    a * (Q.normalizedRep y).val.hom b * a⁻¹) : a = 1 := by
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective a
  obtain ⟨l,B,hl,hB,hf,hg⟩ := (Q.normalized y).choose_spec.2
  change (Q.normalizedRep y).val.hom Q.a = proj (axialDiagonal l) at hf
  change (Q.normalizedRep y).val.hom Q.b = proj B at hg
  rw [← hA]
  apply normalized_axial_pair_projective_conjugator_eq_one l l hl hl A B B _ _ hB hB
  · change proj (axialDiagonal l) = proj (A * axialDiagonal l * A⁻¹)
    rw [map_mul,map_mul,map_inv,← hf,show proj A = a from hA]
    exact ha _
  · change proj B = proj (A * B * A⁻¹)
    rw [map_mul,map_mul,map_inv,← hg,show proj A = a from hA]
    exact ha _

include Q in
theorem compare_lifts {u v : E → Raw} {x : E} (hu : Regular u x) (hv : Regular v x)
    (he : u x = v x) (hc : ∀ᶠ z in 𝓝 x, toMarkedClass (u z) = toMarkedClass (v z)) :
    ∃ a : E → PSL2, Liftable a x ∧ a x = 1 ∧
      ∀ᶠ z in 𝓝 x, ∀ b, (v z).val.hom b = a z * (u z).val.hom b * (a z)⁻¹ := by
  obtain ⟨f,hf,hf'⟩ := local_gauge Q hu
  obtain ⟨k,hk,hk'⟩ := local_gauge Q hv
  refine ⟨_,hk.inv.mul hf,?_,?_⟩
  · have h : f x * (k x)⁻¹ = 1 := by
      apply centralizer Q (toMarkedClass (v x))
      intro b
      have h' := hf'.self_of_nhds b
      rw [he] at h'
      exact h'.trans (by rw [hk'.self_of_nhds b]; group)
    change (k x)⁻¹ * f x = 1
    rw [mul_inv_eq_one.mp h,inv_mul_cancel]
  filter_upwards [hf',hk',hc] with z hfz hkz hcz
  intro b
  have h := hfz b
  rw [hcz,hkz b] at h
  change _ = (k z)⁻¹ * f z * _ * ((k z)⁻¹ * f z)⁻¹
  calc
    _ = (k z)⁻¹ * (k z * (v z).val.hom b * (k z)⁻¹) * k z := by group
    _ = _ := by rw [h]; group

include Q in
theorem compare_velocities {u v : ℝ → Raw} {U T : Co} (hu : Regular u 0) (hv : Regular v 0)
    (hU : Along u U) (hT : Along v T) (he : u 0 = v 0)
    (hc : ∀ᶠ t in 𝓝 0, toMarkedClass (u t) = toMarkedClass (v t)) :
    ∃ X, T = U + cob (u 0) X := by
  obtain ⟨a,ha,ha',he'⟩ := compare_lifts Q hu hv he hc
  obtain ⟨X,hX⟩ := direction ha 1
  obtain ⟨Y,hY⟩ := direction ha.inv 1
  have hX' : Jet a X := hX id rfl (hasDerivAt_id _)
  have hY' : Jet (fun t => (a t)⁻¹) Y := hY id rfl (hasDerivAt_id _)
  refine ⟨X,?_⟩
  funext b
  have h := hX'.conjugation hY' (hU b)
  rw [ha',act_one,one_mul,inv_one,mul_one] at h
  rw [Pi.add_apply,cob,← add_sub_assoc,add_comm (U b)]
  exact (hT b).unique (h.congr (he'.mono fun _ hz => (hz b).symm))


end Goldman

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
