import Papers.WP.Proof.AlgebraicGeometry.ActualAffineMonoEtaleSingleTest
import Papers.WP.Proof.Geometry.RelativeProjectiveLineGlobalMarkRigidity

/-! Reduction of the local lifting problem to points of the nodal chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry WP.Geometry.ThreePatchBase WP.AlgebraicGeometry.MarkedCurves
open scoped WP.Geometry.ThreePatchBase WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.SmoothBaseP1

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart

local notation "model" => globalFourMarkedStableFamily ℂ
local notation "axis" => lineStructureMorphism ℂ
local notation "inclusion" => openPatch ℂ 0
local notation "base" => inclusion ≫ axis
local notation "R₀" => BaseRing ℂ
local notation "ρ₀" => parameterMap ℂ
local notation "U₀" => Spec (CommRingCat.of R₀)
local notation "g₀" => RelativeP1.basePoint ℂ R₀ ρ₀
local notation "a₀" => Spec.map (CommRingCat.ofHom ρ₀)

variable {T : Scheme.{0}}

local notation "X" => (Polynomial.X : Polynomial ℂ)
variable {A K : Type} [CommRing A] [Field K]

private theorem from_line {Y : Scheme.{0}} (e : projectiveLine K ≅ Y) :
    IrreducibleSpace ↥Y := by
  let : IrreducibleSpace ↥(projectiveLine K) :=
    ProjectiveLineGeometry.projectiveLine_irreducible K
  exact Function.Surjective.irreducibleSpace e.hom.continuous e.hom.homeomorph.surjective

private theorem from_comparison {S : Scheme.{0}} {C D : StableMarkedCurveFamily S 0 4}
    (a : C ⟶ D) (h : IrreducibleSpace ↥D.prestable.curve) :
    IrreducibleSpace ↥C.prestable.curve :=
  Function.Surjective.irreducibleSpace a.iso.inv.continuous a.iso.inv.homeomorph.surjective

private theorem irreducible_field
    (z : Spec (CommRingCat.of K) ⟶ Patch ℂ) (h : IsUnit (coeff z X)) :
    IrreducibleSpace ↥(pullback (pullback.snd (model).prestable.projection inclusion) z) := by
  obtain ⟨ρ, hρ, rfl⟩ := exists_point z
  have he : coeff (GeneralMarkedFibre.openPoint ℂ K ρ hρ) = ρ := by
    have hp := coeff_map (GeneralMarkedFibre.openPoint ℂ K ρ hρ)
    rw [GeneralMarkedFibre.openPoint_embedding] at hp
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hp)
  rw [he] at h
  have hv : GeneralFieldFibre.scalarValue ℂ K ρ ≠ 0 := h.ne_zero
  let e : projectiveLine K ≅ pullback (pullback.snd (model).prestable.projection inclusion)
      (GeneralMarkedFibre.openPoint ℂ K ρ hρ) :=
    (GeneralFibreGlobal.nonzeroFibreIso ℂ K ρ hv).symm ≪≫
    (affineComparison ρ hρ).iso.symm ≪≫
    (iteratedPullbackIso (model).prestable.projection inclusion
      (GeneralMarkedFibre.openPoint ℂ K ρ hρ)).symm
  exact from_line e

private theorem selected_field {S V : Scheme.{0}} (G : StableMarkedCurveFamily S 0 4)
    (π : Equiv.Perm (Fin 4))
    (hs : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks π.toEmbedding G))
    (u : T ⟶ S) (v : V ⟶ T)
    (h : IrreducibleSpace ↥(pullback (pullback.snd G.prestable.projection u) v)) :
    IrreducibleSpace ↥(cartesianStableFamily (cartesianStableFamily
      (actualStableSelectedMarks π.toEmbedding G hs) u) v).prestable.curve := h

private theorem chart_field (π : Equiv.Perm (Fin 4))
    (z : Spec (CommRingCat.of K) ⟶ Patch ℂ) (h : IsUnit (coeff z X)) :
    IrreducibleSpace ↥(cartesianStableFamily (affineChart π) z).prestable.curve :=
  selected_field model π (chart π).stable inclusion z (irreducible_field _ h)

private theorem field_factors {K A : Type} [Field K] [CommRing A]
    (I : Ideal A) (hI : I ^ 2 = ⊥)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A)) :
    ∃ z : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (A ⧸ I)),
      z ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = y := by
  let u := Spec.preimage y
  have h : ∀ a ∈ I, u.hom a = 0 := by
    intro a ha
    have ha' := Ideal.pow_mem_pow ha 2
    rw [hI, Ideal.mem_bot] at ha'
    exact sq_eq_zero_iff.mp (by rw [← map_pow, ha', map_zero])
  refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I u.hom h)), ?_⟩
  rw [← Spec.map_comp]
  apply Eq.trans _ (Spec.map_preimage y)
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (Ideal.Quotient.lift_comp_mk I u.hom h)

/-- A unit parameter on the closed subscheme ensures that the entire test family
has irreducible geometric fibres. -/
theorem irreducible_of_unit (π : Equiv.Perm (Fin 4)) (I : Ideal A) (hI : I ^ 2 = ⊥)
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of A)) 0 4)
    (z : Spec (CommRingCat.of (A ⧸ I)) ⟶ Patch ℂ) (h : IsUnit (coeff z X))
    (e : cartesianStableFamily F (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) ⟶
      cartesianStableFamily (affineChart π) z) : ActualMarkedIrreducibleFibres F := by
  intro L _ _ y
  obtain ⟨w, rfl⟩ := field_factors I hI y
  have hu : IsUnit (coeff (w ≫ z) X) := by
    rw [← Spec.map_preimage w, show Spec.preimage w = CommRingCat.ofHom (Spec.preimage w).hom
      from rfl, coeff_comp]
    exact h.map (Spec.preimage w).hom
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let a := ((cartesianStableFamilyComposition i w).app F).inv ≫
    (cartesianStableFamilyFunctor w).map e ≫
      ((cartesianStableFamilyComposition z w).app (affineChart π)).hom
  exact from_comparison a (chart_field π _ hu)

end WP.AlgebraicGeometry.MarkedCurves.FourChart
