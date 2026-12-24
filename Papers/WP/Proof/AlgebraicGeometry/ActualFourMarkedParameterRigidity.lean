import Papers.WP.Proof.AlgebraicGeometry.ActualStableFourMarkedProjectiveCover

/-! The marked parameter in the affine patch is determined by the geometric fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry WP.Geometry.ThreePatchBase WP.AlgebraicGeometry.MarkedCurves
open scoped WP.Geometry.ThreePatchBase WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart

local notation "model" => globalFourMarkedStableFamily ℂ
local notation "axis" => lineStructureMorphism ℂ
local notation "inclusion" => openPatch ℂ 0
local notation "base" => inclusion ≫ axis

variable {K : Type} [Field K]

private theorem affine_injective : Function.Injective (affinePoint K) := by
  intro x y h
  let : IsOpenImmersion (lineChartEmbedding K) :=
    inferInstanceAs (IsOpenImmersion (linePolynomialChart K false))
  unfold affinePoint at h
  have he := Spec.map_injective ((cancel_mono (lineChartEmbedding K)).mp h)
  exact (Polynomial.aeval_X x).symm.trans
    ((ConcreteCategory.congr_hom he Polynomial.X).trans (Polynomial.aeval_X y))

local notation "P" => GeneralFieldFibre.structureMorphism ℂ K
local notation "M" => GeneralMarkedFibre.fieldMark ℂ K
local notation "V" => GeneralFieldFibre.scalarValue ℂ K

variable {ρ τ : Polynomial ℂ →+* K}

private theorem scalar_zero (a : MarkedFamilyIso (P ρ) (P τ) (M ρ) (M τ))
    (hρ : V ρ = 0) : V τ = 0 := by
  by_contra hτ
  let d := (GeneralFibreGlobal.nonzeroFibreIso ℂ K τ hτ).symm ≪≫ a.iso.symm ≪≫
    GeneralFibreGlobal.zeroFibreIso ℂ K ρ hρ
  let : IrreducibleSpace ↥(projectiveLine K) :=
    ProjectiveLineGeometry.projectiveLine_irreducible K
  have : IrreducibleSpace ↥(ProjectiveNode.conic K) :=
    Function.Surjective.irreducibleSpace d.hom.continuous d.hom.homeomorph.surjective
  have h₁ := branch_is_component K true
  have h₂ := branch_is_component K false
  rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at h₁ h₂
  exact branch_ranges_ne K false (h₁.trans h₂.symm)

/-- The original marked comparison on two conics over a common field forces equality
of the two parameter values, including the nodal specialization at zero. -/
theorem scalar_eq (a : MarkedFamilyIso (P ρ) (P τ) (M ρ) (M τ)) : V ρ = V τ := by
  by_cases hρ : V ρ = 0
  · exact hρ.trans (scalar_zero a hρ).symm
  have hτ : V τ ≠ 0 := fun h => hρ (scalar_zero a.symm h)
  let i := GeneralFibreGlobal.nonzeroFibreIso ℂ K ρ hρ
  let j := GeneralFibreGlobal.nonzeroFibreIso ℂ K τ hτ
  let e := i.symm ≪≫ a.iso ≪≫ j
  have hg : e.hom ≫ lineStructureMorphism K = lineStructureMorphism K := by
    have h₁ : i.inv ≫ P ρ = lineStructureMorphism K :=
      GeneralFibreGlobal.nonzeroFibreIso_inv_ground _ _ _ _
    have h₂ : j.inv ≫ P τ = lineStructureMorphism K :=
      GeneralFibreGlobal.nonzeroFibreIso_inv_ground _ _ _ _
    change (i.inv ≫ a.iso.hom ≫ j.hom) ≫ lineStructureMorphism K = _
    rw [Category.assoc, Category.assoc, ← h₂, j.hom_inv_id_assoc, a.hom_over, h₁, h₂]
  have hm (k : Fin 4) (u v : Spec (CommRingCat.of K) ⟶ projectiveLine K)
      (hu : u ≫ i.inv = M ρ k) (hv : v ≫ j.inv = M τ k) : u ≫ e.hom = v := by
    change u ≫ i.inv ≫ a.iso.hom ≫ j.hom = v
    rw [← Category.assoc, hu, ← Category.assoc, a.marks, ← hv, Category.assoc,
      j.inv_hom_id, Category.comp_id]
  have he := ProjectiveLineRigidity.three_point_rigidity K e hg
    (hm 0 _ _ (MarkedFibreRigidity.zero_coordinate ℂ K ρ hρ)
      (MarkedFibreRigidity.zero_coordinate ℂ K τ hτ))
    (hm 3 _ _ (MarkedFibreRigidity.one_coordinate ℂ K ρ hρ)
      (MarkedFibreRigidity.one_coordinate ℂ K τ hτ))
    (hm 1 _ _ (MarkedFibreRigidity.infinity_coordinate ℂ K ρ hρ)
      (MarkedFibreRigidity.infinity_coordinate ℂ K τ hτ))
  have hx := hm 2 _ _ (OriginalMarkedCartier.field_fourth_coordinate K ℂ ρ hρ)
    (OriginalMarkedCartier.field_fourth_coordinate K ℂ τ hτ)
  rw [he, Iso.refl_hom, Category.comp_id] at hx
  exact inv_injective (affine_injective hx)

/-- A point of the affine chart has the unique expected polynomial evaluation. -/
theorem exists_point (z : Spec (CommRingCat.of K) ⟶ Patch ℂ) :
    ∃ (ρ : Polynomial ℂ →+* K) (h : V ρ ≠ 1),
      z = GeneralMarkedFibre.openPoint ℂ K ρ h := by
  let m := z ≫ ProjectiveMarkedSmoothing.baseEmbedding ℂ
  let ρ := (Spec.preimage m).hom
  have h : V ρ ≠ 1 := by
    have hv := ComponentStability.inducedFieldMap_ne_one ℂ (𝟙 (Patch ℂ)) K z
    simpa only [Prestable.inducedFieldMap, Category.comp_id] using hv
  refine ⟨ρ, h, ?_⟩
  apply (cancel_mono (ProjectiveMarkedSmoothing.baseEmbedding ℂ)).mp
  rw [GeneralMarkedFibre.openPoint_embedding]
  exact (Spec.map_preimage m).symm

/-- On the first chart the ordered family detects all field-valued parameters. -/
theorem point_injective (a b : Spec (CommRingCat.of K) ⟶ Patch ℂ)
    (h : a ≫ base = b ≫ base)
    (f : cartesianStableFamily model (a ≫ inclusion) ⟶
      cartesianStableFamily model (b ≫ inclusion)) : a = b := by
  obtain ⟨ρ, hρ, rfl⟩ := exists_point a
  obtain ⟨τ, hτ, rfl⟩ := exists_point b
  have hX := scalar_eq (((affineComparison ρ hρ).symm.trans f).trans (affineComparison τ hτ))
  have he : ρ = τ := by
    apply Polynomial.ringHom_ext' _ hX
    have h₁ := point_ground ρ hρ (ρ.comp Polynomial.C) (fun _ => rfl)
    have h₂ := point_ground τ hτ (τ.comp Polynomial.C) (fun _ => rfl)
    rw [← Category.assoc, ← Category.assoc] at h
    have hh := Spec.map_injective (h₁.symm.trans (h.trans h₂))
    exact congrArg CommRingCat.Hom.hom hh
  subst τ
  rfl

end WP.AlgebraicGeometry.MarkedCurves.FourChart
