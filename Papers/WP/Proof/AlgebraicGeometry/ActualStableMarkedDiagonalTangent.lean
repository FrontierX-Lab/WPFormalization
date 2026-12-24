import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAffineAutomorphismTangent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedIsomorphismSheaf

/-! Infinitesimal rigidity of an affine presentation of the actual marked
automorphism sheaf. Finiteness of geometric points is furnished by stability. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TrivSqZeroExt
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g n)

private abbrev base (B : Type) [CommRing B] [Algebra K B] := Spec.algebraMap K B

/-- Automorphisms of the original ordered family over an affine test scheme. -/
abbrev actualMarkedAffineAutomorphisms (B : Type) [CommRing B] [Algebra K B] :=
  cartesianStableFamily F (base (K := K) B) ⟶ cartesianStableFamily F (base (K := K) B)

variable {B C : Type} [CommRing B] [CommRing C] [Algebra K B] [Algebra K C] (f : B →ₐ[K] C)

private def arrow := Spec.map (CommRingCat.ofHom f.toRingHom)

private theorem arrow_base : arrow f ≫ base (K := K) B = base (K := K) C := by
  unfold arrow base Spec.algebraMap
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext f.commutes))

/-- The map on automorphisms is evaluation of the actual isomorphism sheaf. -/
def actualMarkedAffineAutomorphisms_map :
    actualMarkedAffineAutomorphisms F B → actualMarkedAffineAutomorphisms F C :=
  (actualStableMarkedIsomorphismZariskiSheaf F F).obj.map
    (Over.homMk (arrow f) (arrow_base f) :
      Over.mk (base (K := K) C) ⟶ Over.mk (base (K := K) B)).op

private theorem pull_id (S T : Scheme.{0}) (u : T ⟶ S)
    (b : S ⟶ Spec (CommRingCat.of K)) (c : T ⟶ Spec (CommRingCat.of K)) (h : u ≫ b = c) :
    (actualStableMarkedIsomorphismZariskiSheaf F F).obj.map
      (Over.homMk u h : Over.mk c ⟶ Over.mk b).op (𝟙 (cartesianStableFamily F b)) =
      𝟙 (cartesianStableFamily F c) := by
  subst c
  rw [actualStableMarkedIsomorphismZariskiSheaf_map_comp]
  let E := cartesianStableFamilyComposition (g := g) (n := n) b u
  have h := (cartesianStableFamilyFunctor u).map_id ((cartesianStableFamilyFunctor b).obj F)
  have e := (congrArg (· ≫ E.hom.app F) h).trans (Category.id_comp _)
  exact (congrArg (E.inv.app F ≫ ·) e).trans (E.inv_hom_id_app F)

private theorem pull_comp (S T : Scheme.{0}) (u : T ⟶ S)
    (b : S ⟶ Spec (CommRingCat.of K)) (c : T ⟶ Spec (CommRingCat.of K)) (h : u ≫ b = c)
    (r s : cartesianStableFamily F b ⟶ cartesianStableFamily F b) :
    let m := (actualStableMarkedIsomorphismZariskiSheaf F F).obj.map
      (Over.homMk u h : Over.mk c ⟶ Over.mk b).op
    m (r ≫ s) = m r ≫ m s := by
  subst c
  dsimp only
  rw [actualStableMarkedIsomorphismZariskiSheaf_map_comp,
    actualStableMarkedIsomorphismZariskiSheaf_map_comp,
    actualStableMarkedIsomorphismZariskiSheaf_map_comp, Functor.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]

variable [CharZero K] [IsAlgClosed K]

set_option maxHeartbeats 1600000 in
-- Translate the actual marked composition and its two identities through the representation.
/-- For any finite-type affine representation of this family’s automorphism
sheaf, a marked infinitesimal automorphism reducing to the identity is trivial. -/
theorem actualStableMarkedAffineAutomorphism_no_infinitesimal
    {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (E : ∀ (B : Type) [CommRing B] [Algebra K B],
      (A →ₐ[K] B) ≃ actualMarkedAffineAutomorphisms F B)
    (hE : ∀ (B C : Type) [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
      (f : B →ₐ[K] C) (r : A →ₐ[K] B),
      E C (f.comp r) = actualMarkedAffineAutomorphisms_map F f (E B r))
    (a : actualMarkedAffineAutomorphisms F K[ε])
    (ha : actualMarkedAffineAutomorphisms_map F (fstHom K K K) a = 𝟙 _) : a = 𝟙 _ := by
  let : Finite (actualMarkedAffineAutomorphisms F K) := F.stable K (base (K := K) K)
  let : Finite (A →ₐ[K] K) := Finite.of_injective _ (E K).injective
  let p := (E K).symm (𝟙 _)
  let x := (E K[ε]).symm a
  let comp (D : Type) [CommRing D] [Algebra K D] (r s : A →ₐ[K] D) :=
    (E D).symm (E D r ≫ E D s)
  have hcomp (D : Type) [CommRing D] [Algebra K D] (r s : A →ₐ[K] D) :
      E D (comp D r s) = E D r ≫ E D s := (E D).apply_symm_apply _
  have hp (D : Type) [CommRing D] [Algebra K D] :
      E D ((Algebra.ofId K D).comp p) = 𝟙 _ := by
    rw [hE, show E K p = 𝟙 _ from (E K).apply_symm_apply _]
    exact pull_id F _ _ _ _ _ (arrow_base (Algebra.ofId K D))
  have hx : (fstHom K K K).comp x = p := by
    apply (E K).injective
    rw [hE, show E K[ε] x = a from (E K[ε]).apply_symm_apply _, ha]
    exact ((E K).apply_symm_apply _).symm
  have h : x = (Algebra.ofId K K[ε]).comp p := by
    refine actualFiniteAffineAutomorphism_identity_tangent p comp ?_ ?_ ?_ x
      (fun b => DFunLike.congr_fun hx b)
    · intro D L _ _ _ _ g r s
      apply (E L).injective
      rw [hE, hcomp, hcomp, hE, hE]
      exact pull_comp F _ _ _ _ _ (arrow_base g) _ _
    · intro D _ _ r
      apply (E D).injective
      rw [hcomp, hp, Category.id_comp]
    · intro D _ _ r
      apply (E D).injective
      rw [hcomp, hp, Category.comp_id]
  exact ((E K[ε]).apply_symm_apply a).symm.trans ((congrArg (E K[ε]) h).trans (hp _))

/-- Over the dual numbers, two points of the actual automorphism
scheme agreeing on the closed point coincide. -/
theorem actualStableMarkedAffineAutomorphism_reduction_injective
    {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (E : ∀ (B : Type) [CommRing B] [Algebra K B],
      (A →ₐ[K] B) ≃ actualMarkedAffineAutomorphisms F B)
    (hE : ∀ (B C : Type) [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
      (f : B →ₐ[K] C) (r : A →ₐ[K] B),
      E C (f.comp r) = actualMarkedAffineAutomorphisms_map F f (E B r)) :
    Function.Injective (fun x : A →ₐ[K] K[ε] => (fstHom K K K).comp x) := by
  intro x y hxy
  let f := fstHom K K K
  let a := E K[ε] x
  let b := E K[ε] y
  let m := actualMarkedAffineAutomorphisms_map F f
  have hab : m a = m b :=
    (hE _ _ f x).symm.trans ((congrArg (E K) hxy).trans (hE _ _ f y))
  have hm (r s : actualMarkedAffineAutomorphisms F K[ε]) :
      m (r ≫ s) = m r ≫ m s := pull_comp F _ _ _ _ _ (arrow_base f) r s
  have h : a ≫ inv b = 𝟙 _ := by
    apply actualStableMarkedAffineAutomorphism_no_infinitesimal F E hE
    change m (a ≫ inv b) = _
    rw [hm, hab, ← hm, IsIso.hom_inv_id]
    exact pull_id F _ _ _ _ _ (arrow_base f)
  apply (E K[ε]).injective
  exact (cancel_mono (inv b)).mp (h.trans (IsIso.hom_inv_id b).symm)

end WP.AlgebraicGeometry.MarkedCurves
