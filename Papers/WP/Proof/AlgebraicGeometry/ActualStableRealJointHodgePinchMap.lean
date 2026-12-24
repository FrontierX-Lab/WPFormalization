import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchGenerator

/-! The scheme conormal map identifies with the map on affine cotangent modules. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry.UniversalSmoothing.GRR

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
local notation "k" => Spec (CommRingCat.of K)
local notation:max "pt " A:max => Spec (CommRingCat.of A)
open WP.Geometry.GlobalConormal WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked
variable {A : Type} [CommRing A] [Algebra K A]

variable (ε : A →ₐ[K] K) (η : B →ₐ[K] K) (r : A →ₐ[K] B)
  (h : sectionMap η ≫ Spec.map (CommRingCat.ofHom r.toRingHom) = sectionMap ε)

local notation "φ" => Spec.map (CommRingCat.ofHom r.toRingHom)


local notation "I" => RingHom.ker ε.toRingHom
local notation "H" => RingHom.ker η.toRingHom
local notation "F" => tilde.functor (CommRingCat.of K)
local notation "J" => tilde.adjunction (R := CommRingCat.of K)

theorem equation_vector (x : I) :
    (affineSectionConormalAssociatedIso ε).inv.app ⊤
        ((J).unit.app (ModuleCat.of K (I).Cotangent) ((I).toCotangent x)) =
      (cotangentSection ε x).app ⊤ (1 : Γ(k, ⊤)) := by
  rw [← conormal_value]
  change ((cotangentSection ε x ≫ (affineSectionConormalAssociatedIso ε).hom) ≫
    (affineSectionConormalAssociatedIso ε).inv).app ⊤ (1 : Γ(k, ⊤)) = _
  rw [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rfl

include h in
set_option maxRecDepth 3500 in
set_option maxHeartbeats 1300000 in
-- Compare the two scheme morphisms on all generators via the affine adjunction.
theorem along_affine (l : (I) ≤ (H).comap r) :
    along (sectionMap ε) (sectionMap η) (φ) h ≫ (affineSectionConormalAssociatedIso η).hom =
      (affineSectionConormalAssociatedIso ε).hom ≫
        (F).map (ModuleCat.ofHom (Ideal.mapCotangent (I) (H) r l)) := by
  apply (cancel_epi (affineSectionConormalAssociatedIso ε).inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply ((J).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit]
  refine Eq.trans ?_ ((J).unit.naturality
    (ModuleCat.ofHom (Ideal.mapCotangent (I) (H) r l)))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro u
  obtain ⟨x,rfl⟩ := (I).toCotangent_surjective u
  let y : H := ⟨r x,l x.property⟩
  let t := along (sectionMap ε) (sectionMap η) (φ) h
  change (affineSectionConormalAssociatedIso η).hom.app ⊤
    (t.app ⊤ ((affineSectionConormalAssociatedIso ε).inv.app ⊤
      ((J).unit.app (ModuleCat.of K (I).Cotangent) ((I).toCotangent x)))) =
    (J).unit.app (ModuleCat.of K (H).Cotangent) ((H).toCotangent y)
  rw [equation_vector,← conormal_value]
  change ((cotangentSection ε x ≫ t) ≫ (affineSectionConormalAssociatedIso η).hom).app ⊤
    (1 : Γ(k, ⊤)) = _
  rw [show cotangentSection ε x ≫ t = cotangentSection η y from affine_gen ε η r h x y rfl]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
