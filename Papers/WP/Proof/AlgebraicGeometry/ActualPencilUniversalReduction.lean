import Papers.WP.Proof.AlgebraicGeometry.ActualPencilUniversalComparison

/-! If a framed pencil on the whole curve reduces to the given universal
frame, its classifying map and curve map both reduce to the original arrows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.PencilGrad

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {A D : Type} [CommRing A] [CommRing D] [Algebra ℂ A] [Algebra ℂ D]
    {m g : ℕ} {X Z : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of A)}
    {r : Z ⟶ Spec (CommRingCat.of D)} {i : Z ⟶ X}
    {P : Coordinates Z} {Q : Coordinates X} {B : AffineFrame r P (weight m g) none}
    {u : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of (param m g))}
    {w : Z ⟶ curve (universalParameter m g)}

def specArrow (a : A →ₐ[ℂ] D) := Spec.map (CommRingCat.ofHom a.toRingHom)

theorem specArrow_over (a : A →ₐ[ℂ] D) :
    specArrow a ≫ Spec.algebraMap ℂ A = Spec.algebraMap ℂ D := by
  rw [specArrow, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext a.commutes))

private theorem as_parameter (hu : u ≫ Spec.algebraMap ℂ (param m g) = Spec.algebraMap ℂ D) :
    ∃ a : param m g →ₐ[ℂ] D, specArrow a = u := by
  rw [← Spec.map_preimage u, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp] at hu
  let a : param m g →ₐ[ℂ] D := ⟨(Spec.preimage u).hom,
    fun z => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hu)) z⟩
  exact ⟨a, Spec.map_preimage u⟩

theorem parameter_readout (hu : u ≫ Spec.algebraMap ℂ (param m g) = Spec.algebraMap ℂ D)
    (hw : IsPullback w r (family m g) u)
    (hB : Reduces w B (standardAffineFrame (universalParameter m g))) :
    specArrow (B.point rfl) = u := by
  obtain ⟨a, ha⟩ := as_parameter hu
  have h : w ≫ ground (universalParameter m g) = r ≫ specArrow a := by
    rw [ha]
    exact hw.w
  have he := hB.point a h rfl
  rw [standard_point] at he
  rw [← he]
  exact ha

theorem lift_universal_frame (ρ : A →ₐ[ℂ] D) (H : IsPullback i r q (specArrow ρ))
    (hu : u ≫ Spec.algebraMap ℂ (param m g) = specArrow ρ ≫ Spec.algebraMap ℂ A)
    (hw : IsPullback w r (family m g) u)
    (hB : Reduces w B (standardAffineFrame (universalParameter m g)))
    (E : AffineFrame q Q (weight m g) none) (hE : Reduces i B E) :
    ∃ (t : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (param m g)))
      (v : X ⟶ curve (universalParameter m g)),
      t ≫ Spec.algebraMap ℂ (param m g) = Spec.algebraMap ℂ A ∧
      specArrow ρ ≫ t = u ∧ i ≫ v = w ∧ IsPullback v q (family m g) t := by
  obtain ⟨v, hv, hV⟩ := E.universal_pullback (E.point rfl) rfl
  let t := specArrow (E.point rfl)
  have ht : specArrow ρ ≫ t = u := by
    have h := parameter_readout (hu.trans (specArrow_over ρ)) hw hB
    rw [← h, ← hE.point ρ H.w rfl]
    exact (Spec.map_comp (CommRingCat.ofHom (E.point rfl).toRingHom)
      (CommRingCat.ofHom ρ.toRingHom)).symm
  refine ⟨t, v, specArrow_over _, ht, (hE.comp hV).hom_ext hB ?_, hv⟩
  change (i ≫ v) ≫ family m g = w ≫ family m g
  have he : v ≫ family m g = q ≫ t := hv.w
  rw [Category.assoc, he, ← Category.assoc, H.w, Category.assoc, ht, hw.w]

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
