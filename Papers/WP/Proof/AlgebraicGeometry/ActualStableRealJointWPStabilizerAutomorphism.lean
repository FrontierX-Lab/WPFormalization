import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStabilizerLifts
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMobiusProjectionGerm

/-! Lift a labelled normalizer to a geometric automorphism of the reference deck group. -/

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


open WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (psl_smul_isotopicToIdentity)

theorem Identifies.induced (M : GeometricMarkingGroup P) (h : Identifies ρ ρ α) :
    ∃ b : M.geometricAut, Induces ρ b α := by
  let u := q₀ α
  have hi := h.inverse ρ ρ
  have hR (x : PSL2) : x ∈ ρ.val.hom.range ↔ u * x * u⁻¹ ∈ ρ.val.hom.range := by
    simpa only [map_inv, inv_inv] using hi.1 x
  have hMap : ρ.val.hom.range.map (MulAut.conj u).toMonoidHom = ρ.val.hom.range := by
    apply Subgroup.ext
    intro d
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hR v).mp hv
    · intro hd
      refine ⟨(MulAut.conj u).symm d, (hR _).mpr ?_, (MulAut.conj u).apply_symm_apply d⟩
      change (MulAut.conj u) ((MulAut.conj u).symm d) ∈ ρ.val.hom.range
      rwa [MulEquiv.apply_symm_apply]
  let e : ρ.val.hom.range ≃* ρ.val.hom.range :=
    ((MulAut.conj u).subgroupMap ρ.val.hom.range).trans (MulEquiv.subgroupCongr hMap)
  let r : Deck R.val ≃* ρ.val.hom.range := MonoidHom.ofInjective ρ.property.faithful
  let a : MulAut (Deck R.val) := (r.trans e).trans r.symm
  have ha (d : Deck R.val) : ρ.val.hom (a d) = u * ρ.val.hom d * u⁻¹ := by
    change (r (r.symm (e (r d))) : PSL2) = _
    rw [r.apply_symm_apply]
    rfl
  refine ⟨⟨a, (M.geometric_mem a).mpr ⟨?_, ?_⟩⟩, ha⟩
  · intro j
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hi.2 j
    rw [map_inv, inv_inv] at hb
    refine ⟨b, ρ.property.faithful ?_⟩
    rw [ha, hb, map_mul, map_mul, map_inv]
    dsimp only [u]
    group
  · obtain ⟨f, hf, hfEq⟩ := ρ.property.marking
    let H := Homeomorph.smul (α := ℍ) u
    refine ⟨(f.trans H).trans f.symm,
      plane_isotopicToIdentity_composition
        (plane_isotopicToIdentity_composition hf (psl_smul_isotopicToIdentity u))
        (plane_isotopicToIdentity_symm hf), ?_⟩
    intro d z
    apply f.injective
    change f (f.symm (u • f ((d : PSL2) • z))) = f ((a d : PSL2) • f.symm (u • f z))
    rw [f.apply_symm_apply, hfEq, hfEq, f.apply_symm_apply, ha]
    simp only [mul_smul, inv_smul_smul]

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
