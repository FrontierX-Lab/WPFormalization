import Papers.WP.Proof.Geometry.ActualGlobalSectionConormal
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! The original single section ideal on an affine chart has the actual
augmentation kernel as its global sections. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (ε : S →ₐ[R] R)

private abbrev affineMark : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S) :=
  Spec.map (CommRingCat.ofHom ε.toRingHom)

private theorem affineMark_appTop (r : Γ(Spec (CommRingCat.of S), ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom ((affineMark ε).appTop r) =
      ε ((Scheme.ΓSpecIso (CommRingCat.of S)).hom r) :=
  ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ε.toRingHom)) r

/-- The canonical global section of the actual sheaf kernel is the element
of the affine augmentation ideal obtained from its original inclusion. -/
def affineSectionIdealGlobalSections :
    ↑((moduleSpecΓFunctor (R := CommRingCat.of S)).obj (ideal (affineMark ε))) ≃ₗ[S]
      RingHom.ker ε.toRingHom := by
  let σ := affineMark ε
  let X := Spec (CommRingCat.of S)
  let e := Scheme.ΓSpecIso (CommRingCat.of S)
  let e' := Scheme.ΓSpecIso (CommRingCat.of R)
  have hε : Function.Surjective ε := fun r => ⟨algebraMap R S r, ε.commutes r⟩
  letI : IsClosedImmersion σ := IsClosedImmersion.spec_of_surjective _ hε
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  let K : ModuleCat S := (moduleSpecΓFunctor (R := CommRingCat.of S)).obj (ideal σ)
  let kTop : Γ(ideal σ, ⊤) →ₗ[Γ(X, ⊤)] Γ(X, ⊤) := ((sections (⊤ : X.Opens)).map (inclusion σ)).hom
  have hz (a : Γ(ideal σ, ⊤)) : ε (e.hom (kTop a)) = 0 := by
    have h := congrArg (fun f : ideal σ ⟶ (Scheme.Modules.pushforward σ).obj (unit (Spec (CommRingCat.of R))) =>
      f.app ⊤ a) (inclusion_evaluation σ)
    change σ.appTop (kTop a) = 0 at h
    have he : e'.hom (σ.appTop (kTop a)) = ε (e.hom (kTop a)) := affineMark_appTop ε (kTop a)
    rw [← he, h, map_zero]
  let ΓS := moduleSpecΓFunctor (R := CommRingCat.of S)
  let eS : ModuleCat.of S S ≅ ΓS.obj (unit X) :=
    (tilde.toTildeΓNatIso (R := CommRingCat.of S)).app (ModuleCat.of S S) ≪≫
      ΓS.mapIso (tildeSelf (R := CommRingCat.of S))
  have hS (a : S) : eS.hom a = e.inv a := rfl
  let rawMap : K →ₗ[S] S := (ΓS.map (inclusion σ) ≫ eS.inv).hom
  have hraw (a : K) : rawMap a = e.hom (kTop a) := by
    apply (ConcreteCategory.bijective_of_isIso eS.hom).1
    change eS.hom (eS.inv (kTop a)) = eS.hom (e.hom (kTop a))
    have hleft : eS.hom (eS.inv (kTop a)) = kTop a := ConcreteCategory.congr_hom eS.inv_hom_id (kTop a)
    have hright : eS.hom (e.hom (kTop a)) = kTop a :=
      (hS (e.hom (kTop a))).trans (ConcreteCategory.congr_hom e.hom_inv_id (kTop a))
    exact hleft.trans hright.symm
  let map := rawMap.codRestrict (RingHom.ker ε.toRingHom) (fun a => by
    rw [RingHom.mem_ker, hraw a]
    exact hz a)
  refine LinearEquiv.ofBijective map ⟨?_, ?_⟩
  · intro a b h
    let eK := idealSectionsIso σ ⊤
    have hi (c : Γ(ideal σ, ⊤)) : (eK.hom c).val = kTop c := by
      have hh := ConcreteCategory.congr_hom (idealSectionsIso_inv_inclusion σ ⊤) (eK.hom c)
      change kTop (eK.inv (eK.hom c)) = (eK.hom c).val at hh
      have hh' : eK.inv (eK.hom c) = c := ConcreteCategory.congr_hom eK.hom_inv_id c
      exact hh.symm.trans (congrArg kTop hh')
    change (a : Γ(ideal σ, ⊤)) = (b : Γ(ideal σ, ⊤))
    apply (ConcreteCategory.bijective_of_isIso eK.hom).1
    apply Subtype.ext
    rw [hi a, hi b]
    apply (ConcreteCategory.bijective_of_isIso e.hom).1
    rw [← hraw a, ← hraw b]
    exact congrArg Subtype.val h
  · intro r
    let q := e.inv r
    have hq : q ∈ σ.ker.ideal U := by
      rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
      change σ.appTop q = 0
      apply (ConcreteCategory.bijective_of_isIso e'.hom).1
      have he : e'.hom (σ.appTop q) = ε (e.hom q) := affineMark_appTop ε q
      rw [map_zero, he]
      change ε (e.hom (e.inv r)) = 0
      rw [Iso.inv_hom_id_apply]
      exact RingHom.mem_ker.mp r.property
    obtain ⟨a, ha⟩ := (Set.ext_iff.mp (inclusion_range σ U) q).mpr hq
    refine ⟨a, Subtype.ext ?_⟩
    change kTop a = q at ha
    change rawMap a = r
    exact (hraw (a : K)).trans ((congrArg (fun b => e.hom b) ha).trans
      (ConcreteCategory.congr_hom e.inv_hom_id (r : S)))

end WP.AlgebraicGeometry.MarkedCurves
