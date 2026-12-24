import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleMarkedCartesianNeighbourhood
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCartierChart
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedConicModification


/-! Separating two marked sections that meet in the smooth locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))

variable [IsLocalRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (i : Fin n)

set_option maxHeartbeats 1100000 in
-- The standard smooth chart is transported along the canonical affine base isomorphism.
/-- Obtain a standard smooth affine chart over the original local base,
including the entire given section. -/
theorem standard_marked_chart :
    ∃ (D : CommRingCat.{0}) (f : CommRingCat.of R ⟶ D) (j : Spec D ⟶ F.prestable.curve)
      (v : B ⟶ Spec D), f.hom.IsStandardSmooth ∧ IsOpenImmersion j ∧
      j ≫ F.prestable.projection = Spec.map f ∧ v ≫ j = F.prestable.marks i := by
  let N := F.prestable.smoothMarks i
  let p := N.j ≫ F.prestable.projection
  let x := N.sectionLift (IsLocalRing.closedPoint R)
  let : IsOpenImmersion N.j := N.open_j
  let : Smooth p := N.smooth
  obtain ⟨U,_,O,hO,hx,hle,hStd⟩ :=
    (Smooth.iff_forall_exists_isStandardSmooth (f := p)).mp inferInstance x
  have hproj : N.sectionLift ≫ p = 𝟙 _ := by
    rw [show p = N.j ≫ _ from rfl, ← Category.assoc,N.factor,F.prestable.section_eq]
  have he : p x = IsLocalRing.closedPoint R :=
    congrArg (fun a => a (IsLocalRing.closedPoint R)) hproj
  have hU : U = ⊤ := (IsLocalRing.closedPoint_mem_iff U).mp (he ▸ hle hx)
  subst U
  let R' := CommRingCat.of R
  let t := (p.appLE (⊤ : (Spec R').Opens) O hle).hom
  let e := (Scheme.ΓSpecIso R').commRingCatIsoToRingEquiv.symm
  have h : (t.comp e.toRingHom).IsStandardSmooth := by
    let : Algebra Γ(Spec R',⊤) Γ(N.U,O) := t.toAlgebra
    obtain ⟨ι,σ,hσ,hι,⟨P⟩⟩ := hStd.toAlgebra.out
    have h₀ : t.IsStandardSmoothOfRelativeDimension P.dimension :=
      P.isStandardSmoothOfRelativeDimension rfl
    have h₁ := (RingHom.isStandardSmoothOfRelativeDimension_respectsIso
      (n := P.dimension)).right t e h₀
    let : Algebra R Γ(N.U,O) := (t.comp e.toRingHom).toAlgebra
    let : Algebra.IsStandardSmoothOfRelativeDimension P.dimension R Γ(N.U,O) := h₁
    exact Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth P.dimension
  let H := isAffineOpen_top (Spec R')
  have HT : H.fromSpec = Spec.map (Scheme.ΓSpecIso R').inv := by
    apply (cancel_mono (Spec R').toSpecΓ).mp
    rw [H.fromSpec_toSpecΓ, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
    simp
  obtain ⟨v,hv⟩ := lift_local hO.fromSpec N.sectionLift (by rwa [hO.range_fromSpec])
  refine ⟨_,CommRingCat.ofHom (t.comp e.toRingHom),hO.fromSpec ≫ N.j,v,h,
    inferInstance,?_,?_⟩
  · rw [Category.assoc]
    change hO.fromSpec ≫ p = _
    rw [← H.SpecMap_appLE_fromSpec p hO hle, HT, ← Spec.map_comp]
    rfl
  rw [← Category.assoc,hv,N.factor]

set_option maxHeartbeats 900000 in
-- Dimension one of the actual chart follows from its pointed geometric fibre.
/-- The marked curve has an étale coordinate through its entire section. -/
theorem etale_marked_chart :
    ∃ (W : Scheme.{0}) (j : W ⟶ F.prestable.curve) (c : W ⟶ A)
      (v : B ⟶ W), IsOpenImmersion j ∧ Etale c ∧
      c ≫ axis R = j ≫ F.prestable.projection ∧ v ≫ j = F.prestable.marks i := by
  obtain ⟨D,f,j,v,hf,hj,hp,hv⟩ := standard_marked_chart F i
  let : Algebra R D := f.hom.toAlgebra
  let : Algebra.IsStandardSmooth R D := hf
  have he : f ≫ Spec.preimage v = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage,← hp,← Category.assoc,hv,F.prestable.section_eq,Spec.map_id]
  let u : D →ₐ[R] R := {
    (Spec.preimage v).hom with
    commutes' r := congrArg (fun m : CommRingCat.of R ⟶ CommRingCat.of R => m r) he }
  have hu : Spec.map (CommRingCat.ofHom u.toRingHom) ≫ j = F.prestable.marks i := by
    change Spec.map (Spec.preimage v) ≫ _ = _
    rw [Spec.map_preimage,hv]
  obtain ⟨_,_,_,_,⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := R) (S := D)
  let : Algebra.IsStandardSmoothOfRelativeDimension P.dimension R D :=
    P.isStandardSmoothOfRelativeDimension rfl
  have hDim := stableMarkedAffineChart_relativeDimension_eq_one (d := P.dimension)
    u F i j (IsLocalRing.closedPoint R) hp hu
  let : Algebra.IsStandardSmoothOfRelativeDimension 1 R D :=
    hDim ▸ P.isStandardSmoothOfRelativeDimension rfl
  obtain ⟨a,ha⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 R D
  let e := (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm
  let z := a.comp e.toAlgHom
  have ht : z.toRingHom.Etale := RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective e.bijective) (show a.toRingHom.Etale from ha)
  refine ⟨_,j,Spec.map (CommRingCat.ofHom z.toRingHom),v,hj,
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr ht,?_,hv⟩
  rw [axis, ← Spec.map_comp,hp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext z.commutes))

end WP.AlgebraicGeometry.MarkedCurves.SepTree
