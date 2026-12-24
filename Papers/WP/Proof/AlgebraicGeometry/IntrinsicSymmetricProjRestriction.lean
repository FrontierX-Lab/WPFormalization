import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIncidenceIntrinsicProj
import Papers.WP.Proof.AlgebraicGeometry.SymmetricPresentationSemilinear

/-! Actual restriction maps of the intrinsic symmetric projective schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry HomogeneousIdeal

namespace WP.AlgebraicGeometry

variable {R S T M N P : Type} [CommRing R] [CommRing S] [CommRing T]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N] [AddCommMonoid P] [Module T P]

private abbrev G := symmetricPresentationGrading
local instance symmetricProjRestrictionGrading (R M : Type) [CommRing R] [AddCommMonoid M] [Module R M] :
    GradedAlgebra (G R M) := symmetricPresentation_gradedAlgebra R M

def symmetricProjGradedRestriction (f : R →+* S) (l : M →ₛₗ[f] N) : G R M →+*ᵍ G S N where
  toRingHom := symmetricPresentationSemilinear f l
  map_mem {n} {_} hx := symmetricPresentationSemilinear_mem f l n hx

theorem symmetricProjGradedRestriction_irrelevant (f : R →+* S) (l : M →ₛₗ[f] N)
    (hl : Submodule.span S (Set.range l) = ⊤) :
    HomogeneousIdeal.irrelevant (G S N) ≤ (HomogeneousIdeal.irrelevant (G R M)).map
      (symmetricProjGradedRestriction f l) := by
  apply toIdeal_le_toIdeal_iff.mp
  rw [HomogeneousIdeal.toIdeal_map, HomogeneousIdeal.toIdeal_irrelevant_le]
  let g := symmetricProjGradedRestriction f l
  let I := (HomogeneousIdeal.irrelevant (G R M)).toIdeal.map (g : SymmetricPresentation R M →+*
    SymmetricPresentation S N)
  have hOne (x : SymmetricPresentation S N) (hx : x ∈ G S N 1) : x ∈ I := by
    rw [show G S N 1 = LinearMap.range (symmetricPresentationGenerator S N) from symmetricPresentation_degreeOne _ _] at hx
    obtain ⟨m, rfl⟩ := hx
    have hm : m ∈ Submodule.span S (Set.range l) := by rw [hl]; exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨n, rfl⟩ := hm
      rw [← symmetricPresentationSemilinear_generator f l]
      apply Ideal.mem_map_of_mem
      apply HomogeneousIdeal.mem_irrelevant_of_mem (G R M) Nat.zero_lt_one
      rw [show G R M 1 = LinearMap.range (symmetricPresentationGenerator R M) from symmetricPresentation_degreeOne _ _]
      exact ⟨n, rfl⟩
    | zero => simpa only [map_zero] using I.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact I.add_mem hx hy
    | smul s x _ hx =>
      rw [map_smul]
      rw [Algebra.smul_def s (symmetricPresentationGenerator S N x)]
      exact I.mul_mem_left _ hx
  intro n hn y hy
  change y ∈ I
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  change y ∈ G S N (n + 1) at hy
  rw [show G S N (n + 1) = G S N 1 ^ (n + 1) from
    polynomialQuotient_component_pow (symmetricLinearityIdeal S N) _, Submodule.pow_succ] at hy
  exact Submodule.mul_induction_on' (fun x _ y hy => I.mul_mem_left x (hOne y hy))
    (fun _ _ _ _ hx hy => I.add_mem hx hy) hy

/-- The intrinsic projective scheme restricts along the original coefficient and module maps
whenever the scalar extension generates the target module. -/
def intrinsicSymmetricProjRestriction (f : R →+* S) (l : M →ₛₗ[f] N)
    (hl : Submodule.span S (Set.range l) = ⊤) :
    intrinsicSymmetricProj S N ⟶ intrinsicSymmetricProj R M :=
  Proj.map (symmetricProjGradedRestriction f l) (symmetricProjGradedRestriction_irrelevant f l hl)

/-- The restriction of the actual Proj scheme is over the literal coefficient restriction. -/
theorem intrinsicSymmetricProjRestriction_over (f : R →+* S) (l : M →ₛₗ[f] N)
    (hl : Submodule.span S (Set.range l) = ⊤) :
    intrinsicSymmetricProjRestriction f l hl ≫ intrinsicSymmetricProj_toBase R M =
      intrinsicSymmetricProj_toBase S N ≫ Spec.map (CommRingCat.ofHom f) := by
  unfold intrinsicSymmetricProjRestriction intrinsicSymmetricProj_toBase
  rw [← Category.assoc, proj_map_toSpecZero, Category.assoc, ← Spec.map_comp, Category.assoc, ← Spec.map_comp]
  apply congrArg (Proj.toSpecZero (G S N) ≫ ·)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  apply Subtype.ext
  exact symmetricPresentationSemilinear_coeff f l r

/-- Identity restrictions induce the identity morphism. -/
theorem intrinsicSymmetricProjRestriction_id
    (h : Submodule.span R (Set.range (LinearMap.id : M →ₗ[R] M)) = ⊤) :
    intrinsicSymmetricProjRestriction (RingHom.id R) (LinearMap.id : M →ₗ[R] M) h = 𝟙 _ := by
  have hId : symmetricProjGradedRestriction (RingHom.id R) (LinearMap.id : M →ₗ[R] M) =
      GradedRingHom.id (G R M) := by
    ext x
    exact RingHom.congr_fun symmetricPresentationSemilinear_id x
  have hCongr (g₁ g₂ : G R M →+*ᵍ G R M)
      (h₁ : HomogeneousIdeal.irrelevant (G R M) ≤ (HomogeneousIdeal.irrelevant (G R M)).map g₁)
      (h₂ : HomogeneousIdeal.irrelevant (G R M) ≤ (HomogeneousIdeal.irrelevant (G R M)).map g₂)
      (he : g₁ = g₂) : Proj.map g₁ h₁ = Proj.map g₂ h₂ := by
    subst g₂
    rfl
  exact (hCongr _ _ _ (by simp) hId).trans Proj.map_id

/-- The actual projective morphisms compose under successive restrictions of the original module. -/
theorem intrinsicSymmetricProjRestriction_comp (f : R →+* S) (g : S →+* T)
    (l : M →ₛₗ[f] N) (k : N →ₛₗ[g] P) [RingHomCompTriple f g (g.comp f)]
    (hl : Submodule.span S (Set.range l) = ⊤) (hk : Submodule.span T (Set.range k) = ⊤)
    (hkl : Submodule.span T (Set.range (k.comp l : M →ₛₗ[g.comp f] P)) = ⊤) :
    intrinsicSymmetricProjRestriction g k hk ≫ intrinsicSymmetricProjRestriction f l hl =
      intrinsicSymmetricProjRestriction (g.comp f) (k.comp l) hkl := by
  unfold intrinsicSymmetricProjRestriction
  rw [← Proj.map_comp]
  have eq : (symmetricProjGradedRestriction g k).comp (symmetricProjGradedRestriction f l) =
      symmetricProjGradedRestriction (g.comp f) (k.comp l) := by
    ext x
    exact (RingHom.congr_fun (symmetricPresentationSemilinear_comp f g l k) x).symm
  congr

end WP.AlgebraicGeometry
