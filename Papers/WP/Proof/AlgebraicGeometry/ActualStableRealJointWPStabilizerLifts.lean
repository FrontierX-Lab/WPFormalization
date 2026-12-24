import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStabilizerGraph

/-! Every geometric stabilizer element acts on the actual pointed compactification. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open Function.Periodic
open scoped UpperHalfPlane Manifold

namespace Filling
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift


open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Spectral.ActualCuspCountProof

open WP.V5.Local.WPSource
open WP.V5.GenuineChildCut

variable {g n : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "G₀" => BorderedWP.markedImage ρ
local notation "Δ₀" => linearGroup G₀


open WP.V5.Local.BorderedSource WP.V5.Spectral.PantsConjugacyProof
open WP.Geometry.HyperbolicModel.Axial
local notation "q₀" => (QuotientGroup.mk' _ : SL₂ →* PSL2)
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ₀

variable {M : GeometricMarkingGroup P} (C : BorderedWP.InversePrecompositionAction P 0 M)
  {b c : M.geometricAut} {α β : SL₂}
local notation "mc" => mappingClassOf P M


theorem Induces.identifies (h : Induces ρ b α) : Identifies ρ ρ α := by
  have ht (d : Deck R.val) : ρ.val.hom (b.val.symm d) = (q₀ α)⁻¹ * ρ.val.hom d * q₀ α := by
    have hh := h (b.val.symm d)
    rw [b.val.apply_symm_apply] at hh
    rw [hh]
    group
  constructor
  · intro x
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨b.val.symm d, ht d⟩
    · rintro ⟨d, hd⟩
      refine ⟨b.val d, ?_⟩
      rw [h d, hd]
      group
  · intro i
    obtain ⟨d, hd⟩ := ((M.geometric_mem _).mp (b⁻¹).property).1 i
    change b.val.symm (P.generator i) = d * P.generator i * d⁻¹ at hd
    have hh := ht (P.generator i)
    rw [hd, map_mul, map_mul, map_inv] at hh
    refine ⟨ρ.val.hom d, ⟨d, rfl⟩, ?_⟩
    rw [hh]
    group

theorem stabilized_iff (b : M.geometricAut) :
    mc b ∈ BorderedWP.actualStabilizer P 0 C (BorderedWP.toMarkedClass ρ) ↔
      ∃ α, Induces ρ b α := by
  change C.action.smul (mc b) (BorderedWP.toMarkedClass ρ) = BorderedWP.toMarkedClass ρ ↔ _
  rw [C.on_representatives]
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := conjugate_of_marked_class_eq ρ _ hx.symm
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective t
    change q₀ A = t at hA
    refine ⟨A, fun d => ?_⟩
    have he := ht (b.val d)
    change ρ.val.hom (b.val.symm (b.val d)) = _ at he
    rw [b.val.symm_apply_apply] at he
    rw [hA, he]
    group
  · rintro ⟨A, hA⟩
    apply Quot.sound
    refine ⟨(q₀ A)⁻¹, fun d => ?_⟩
    have hh := hA (b.val.symm d)
    rw [b.val.apply_symm_apply] at hh
    change ρ.val.hom d = ((q₀ A)⁻¹)⁻¹ * ρ.val.hom (b.val.symm d) * (q₀ A)⁻¹
    rwa [inv_inv]

theorem Represents.total (s : BorderedWP.actualStabilizer P 0 C (BorderedWP.toMarkedClass ρ)) :
    ∃ f, Represents ρ C s f := by
  let := M.inner_normal
  have hs : Function.Surjective (mc) := QuotientGroup.mk'_surjective M.inner
  obtain ⟨b, hb⟩ := hs s.val
  obtain ⟨A, hA⟩ := (stabilized_iff ρ C b).mp (hb.symm ▸ s.property)
  have h := hA.identifies ρ
  exact ⟨⟨h.equivalence ρ ρ, h.marked ρ ρ⟩, b, hb, A, hA, h.project ρ ρ⟩

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
