import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjQuotientSection

/-! Naturality of the actual canonical quotient mark for a commuting square of
coefficient and module restrictions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

variable {A A' B B' M M' L L' : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
  [AddCommMonoid M] [Module A M] [AddCommMonoid M'] [Module A' M']
  [AddCommMonoid L] [Module B L] [AddCommMonoid L'] [Module B' L']
  (a : A →+* A') (b : B →+* B') (f : A →+* B) (g : A' →+* B')
  (l : M →ₛₗ[f] L) (k : M' →ₛₗ[g] L') (r : M →ₛₗ[a] M') (t : L →ₛₗ[b] L')
  (hl : Function.Surjective l) (hk : Function.Surjective k)
  (hr : Submodule.span A' (Set.range r) = ⊤) (ht : Submodule.span B' (Set.range t) = ⊤)
  (e : L ≃ₗ[B] B) (e' : L' ≃ₗ[B'] B')

private theorem moduleRestriction_proj_congr {i j : A →+* B'} {u : M →ₛₗ[i] L'} {v : M →ₛₗ[j] L'}
    (hu : Submodule.span B' (Set.range u) = ⊤) (hv : Submodule.span B' (Set.range v) = ⊤)
    (h : i = j) (he : ∀ m, u m = v m) :
    intrinsicSymmetricProjRestriction i u hu = intrinsicSymmetricProjRestriction j v hv := by
  subst j
  obtain rfl : u = v := LinearMap.ext he
  rfl

include ht in
/-- The actual projective marking agrees across any commuting restriction square
of the original module and its quotient line. -/
theorem intrinsicSymmetricProjQuotientSection_naturality (hc : g.comp a = b.comp f)
    (h : ∀ m, k (r m) = t (l m)) :
    intrinsicSymmetricProjQuotientSection g k hk e' ≫ intrinsicSymmetricProjRestriction a r hr =
      Spec.map (CommRingCat.ofHom b) ≫ intrinsicSymmetricProjQuotientSection f l hl e := by
  let : RingHomCompTriple a g (g.comp a) := ⟨rfl⟩
  let : RingHomCompTriple f b (b.comp f) := ⟨rfl⟩
  let u : M →ₛₗ[g.comp a] L' := k.comp r
  let v : M →ₛₗ[b.comp f] L' := t.comp l
  have hu : Submodule.span B' (Set.range u) = ⊤ := by
    let W := Submodule.span B' (Set.range u)
    have H (x : M') : k x ∈ W := by
      have hx : x ∈ Submodule.span A' (Set.range r) := by rw [hr]; exact Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨m, rfl⟩ := hy
        exact Submodule.subset_span ⟨m, rfl⟩
      | zero => rw [map_zero]; exact W.zero_mem
      | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
      | smul a x _ hx => rw [map_smulₛₗ]; exact W.smul_mem _ hx
    apply top_unique
    intro y _
    obtain ⟨m, rfl⟩ := hk y
    exact H m
  have hRange : Set.range u = Set.range v :=
    congrArg Set.range (funext h)
  have hv : Submodule.span B' (Set.range v) = ⊤ := by rwa [← hRange]
  have hL : Submodule.span B (Set.range l) = ⊤ := by rw [Set.range_eq_univ.mpr hl, Submodule.span_univ]
  have hL' : Submodule.span B' (Set.range k) = ⊤ := by rw [Set.range_eq_univ.mpr hk, Submodule.span_univ]
  have hProj :
      intrinsicSymmetricProjRestriction g k hL' ≫ intrinsicSymmetricProjRestriction a r hr =
        intrinsicSymmetricProjRestriction b t ht ≫ intrinsicSymmetricProjRestriction f l hL := by
    rw [intrinsicSymmetricProjRestriction_comp a g r k hr hL' hu,
      intrinsicSymmetricProjRestriction_comp f b l t hL ht hv]
    exact moduleRestriction_proj_congr hu hv hc h
  let : IsIso (intrinsicSymmetricProj_toBase B L) := intrinsicSymmetricProj_toBase_isIso_of_rankOne e
  let : IsIso (intrinsicSymmetricProj_toBase B' L') := intrinsicSymmetricProj_toBase_isIso_of_rankOne e'
  have hTop :
      inv (intrinsicSymmetricProj_toBase B' L') ≫ intrinsicSymmetricProjRestriction b t ht =
        Spec.map (CommRingCat.ofHom b) ≫ inv (intrinsicSymmetricProj_toBase B L) := by
    apply (cancel_mono (intrinsicSymmetricProj_toBase B L)).mp
    rw [Category.assoc, intrinsicSymmetricProjRestriction_over b t ht]
    simp
  change (inv (intrinsicSymmetricProj_toBase B' L') ≫ intrinsicSymmetricProjRestriction g k hL') ≫
      intrinsicSymmetricProjRestriction a r hr =
    Spec.map (CommRingCat.ofHom b) ≫ inv (intrinsicSymmetricProj_toBase B L) ≫ intrinsicSymmetricProjRestriction f l hL
  rw [Category.assoc, hProj, ← Category.assoc, hTop, Category.assoc]

end WP.AlgebraicGeometry
