import Papers.WP.Proof.AlgebraicGeometry.ActualSimplePoleCech
import Papers.WP.Proof.Geometry.Node.ProjectiveLineGlobalSections
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! The literal principal ideal of an actual marked field point, its
open complement, and the kernel on a smaller affine neighborhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} {U A : X.Opens}

/-- A restriction between actual open subschemes agrees with restriction
of sections on the original scheme under the canonical section isomorphisms. -/
theorem actualPoleRestrict_appTop (h : A ≤ U) :
    U.topIso.inv ≫ (X.homOfLE h).appTop = actualPoleRestrict h ≫ A.topIso.inv := by
  rw [Scheme.homOfLE_appTop, Scheme.Opens.topIso_inv, Scheme.Opens.topIso_inv,
    ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- The affine piece of the actual point ideal is the kernel of evaluation
in the affine open through which the point factors. -/
theorem actualRationalPoint_kernelOnAffineOpen (hU : IsAffineOpen U)
    (j : Spec (CommRingCat.of K) ⟶ U.toScheme) (s : Spec (CommRingCat.of K) ⟶ X)
    (hs : j ≫ U.ι = s) [QuasiCompact s] :
    s.ker.ideal ⟨U, hU⟩ = RingHom.ker (U.topIso.inv ≫ j.appTop).hom := by
  have hTop : s ⁻¹ᵁ U = ⊤ := by rw [← hs]; simp
  have hLE : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr
  have hMap : s.appLE U ⊤ hTop.ge = U.topIso.inv ≫ j.appTop := by
    have hc := Scheme.Hom.appLE_comp_appLE j U.ι U ⊤ ⊤ (by simp) (by simp)
    rw [hLE] at hc
    subst s
    have hjTop : j.appLE ⊤ ⊤ (by simp) = j.appTop := by
      simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    exact hc.symm.trans (congrArg (fun k => U.topIso.inv ≫ k) hjTop)
  rw [Scheme.Hom.ker_apply, ← hMap, Scheme.Hom.appLE, CommRingCat.hom_comp]
  apply (RingHom.ker_comp_of_injective _ _).symm
  let e := (eqToIso hTop).op
  have he : (homOfLE hTop.ge).op = e.inv := Subsingleton.elim _ _
  rw [he]
  exact (ConcreteCategory.bijective_of_isIso ((Spec (CommRingCat.of K)).presheaf.mapIso e).inv).1

/-- The basic open of the actual generator is the intersection with the
complement of the original point. -/
theorem actualRationalPoint_basicOpen_eq_complement (hU : IsAffineOpen U)
    (j : Spec (CommRingCat.of K) ⟶ U.toScheme) (s : Spec (CommRingCat.of K) ⟶ X)
    (hs : j ≫ U.ι = s) [IsClosedImmersion s] (t : Γ(X, U))
    (hKer : RingHom.ker (U.topIso.inv ≫ j.appTop).hom = Ideal.span {t}) :
    X.basicOpen t = U ⊓ ⟨(Set.range s)ᶜ, s.isClosedEmbedding.isClosed_range.isOpen_compl⟩ := by
  let V : X.Opens := ⟨(Set.range s)ᶜ, s.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  change X.basicOpen t = U ⊓ V
  have hi := s.ker.coe_support_inter ⟨U, hU⟩
  rw [actualRationalPoint_kernelOnAffineOpen hU j s hs, hKer, X.zeroLocus_span,
    X.zeroLocus_singleton, Scheme.Hom.support_ker,
    s.isClosedEmbedding.isClosed_range.closure_eq] at hi
  apply Opens.ext
  ext x
  constructor
  · intro hx
    have hxU := X.basicOpen_le t hx
    refine ⟨hxU, ?_⟩
    intro h
    exact ((hi ▸ (show x ∈ Set.range s ∩ U from ⟨h, hxU⟩)).1) hx
  · rintro ⟨hxU, hxV⟩
    by_contra hx
    exact hxV ((hi.symm ▸ (show x ∈ (↑(X.basicOpen t) : Set X)ᶜ ∩ U from ⟨hx, hxU⟩)).1)

/-- Restricting to a smaller affine neighborhood and multiplying the
original local equation by a unit preserves the exact point ideal. -/
theorem actualRationalPoint_kernelOnSmallerAffineOpen (hU : IsAffineOpen U)
    (hA : IsAffineOpen A) (hAU : A ≤ U)
    (j : Spec (CommRingCat.of K) ⟶ U.toScheme) (j' : Spec (CommRingCat.of K) ⟶ A.toScheme)
    (s : Spec (CommRingCat.of K) ⟶ X)
    (hs : j ≫ U.ι = s) (hs' : j' ≫ A.ι = s) [QuasiCompact s]
    (t : Γ(X, U)) (hKer : RingHom.ker (U.topIso.inv ≫ j.appTop).hom = Ideal.span {t})
    (g : Γ(X, A)) (w : Γ(X, A)ˣ)
    (hg : g = actualPoleRestrict hAU t * (w : Γ(X, A))) :
    RingHom.ker (WP.Geometry.GroundSections.evaluation j').hom = Ideal.span {A.topIso.inv g} := by
  have hI := s.ker.map_ideal (U := ⟨A, hA⟩) (V := ⟨U, hU⟩) hAU
  rw [actualRationalPoint_kernelOnAffineOpen hU j s hs,
    actualRationalPoint_kernelOnAffineOpen hA j' s hs', hKer,
    Ideal.map_span, Set.image_singleton, ← Ideal.span_singleton_mul_right_unit w.isUnit] at hI
  change Ideal.span {actualPoleRestrict hAU t * (w : Γ(X, A))} = _ at hI
  rw [← hg] at hI
  have hI' := congrArg (Ideal.map A.topIso.inv.hom) hI.symm
  rw [Ideal.map_span, Set.image_singleton] at hI'
  rw [← hI']
  symm
  ext x
  rw [Ideal.mem_map_iff_of_surjective _ (ConcreteCategory.bijective_of_isIso A.topIso.inv).2]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (Scheme.ΓSpecIso (CommRingCat.of K)).hom (j'.appTop (A.topIso.inv y)) = 0
    change j'.appTop (A.topIso.inv y) = 0 at hy
    rw [hy, map_zero]
  · intro hx
    refine ⟨A.topIso.hom x, ?_, Iso.hom_inv_id_apply A.topIso x⟩
    change j'.appTop (A.topIso.inv (A.topIso.hom x)) = 0
    rw [Iso.hom_inv_id_apply]
    change (Scheme.ΓSpecIso (CommRingCat.of K)).hom (j'.appTop x) = 0 at hx
    exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom).1).mp hx

end WP.AlgebraicGeometry.MarkedCurves
