import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjQuotientSection

/-! A projective value of a semilinear functional whose image spans a
line. It behaves functorially when restricting to a smaller open or
multiplying the functional by a unit, without a surjectivity hypothesis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

variable {A B C M L N : Type} [CommRing A] [CommRing B] [CommRing C]
    [AddCommMonoid M] [Module A M] [AddCommMonoid L] [Module B L]
    [AddCommMonoid N] [Module C N]

variable (f : A →+* B) (l : M →ₛₗ[f] L)
    (hl : Submodule.span B (Set.range l) = ⊤) (e : L ≃ₗ[B] B)

/-- A spanning line after changing the coefficient ring determines an actual morphism
to the symmetric Proj of the original module. -/
def actualSymmetricProjEvaluation : Spec (CommRingCat.of B) ⟶ intrinsicSymmetricProj A M := by
  let _ : IsIso (intrinsicSymmetricProj_toBase B L) :=
    intrinsicSymmetricProj_toBase_isIso_of_rankOne e
  exact inv (intrinsicSymmetricProj_toBase B L) ≫ intrinsicSymmetricProjRestriction f l hl

/-- The projective value lies over the prescribed affine comparison. -/
theorem actualSymmetricProjEvaluation_over :
    actualSymmetricProjEvaluation f l hl e ≫ intrinsicSymmetricProj_toBase A M =
      Spec.map (CommRingCat.ofHom f) := by
  unfold actualSymmetricProjEvaluation
  rw [Category.assoc, intrinsicSymmetricProjRestriction_over]
  simp

private theorem eval_congr {i j : A →+* C} {u : M →ₛₗ[i] N} {v : M →ₛₗ[j] N}
    (hu : Submodule.span C (Set.range u) = ⊤) (hv : Submodule.span C (Set.range v) = ⊤)
    (h : i = j) (he : ∀ m, u m = v m) :
    intrinsicSymmetricProjRestriction i u hu = intrinsicSymmetricProjRestriction j v hv := by
  subst j
  obtain rfl : u = v := LinearMap.ext he
  rfl

set_option maxHeartbeats 1000000 in
-- Compare the two actual graded maps under the change of coefficient and of line.
/-- A generating change of target line commutes with projective evaluation. -/
theorem actualSymmetricProjEvaluation_change (g : A →+* C) (k : M →ₛₗ[g] N)
    (hk : Submodule.span C (Set.range k) = ⊤) (e' : N ≃ₗ[C] C)
    (b : B →+* C) (t : L →ₛₗ[b] N) (ht : Submodule.span C (Set.range t) = ⊤)
    (hc : g = b.comp f) (h : ∀ m, k m = t (l m)) :
    actualSymmetricProjEvaluation g k hk e' =
      Spec.map (CommRingCat.ofHom b) ≫ actualSymmetricProjEvaluation f l hl e := by
  let _ : RingHomCompTriple f b (b.comp f) := ⟨rfl⟩
  let v : M →ₛₗ[b.comp f] N := t.comp l
  have hr : Set.range k = Set.range v := congrArg Set.range (funext h)
  have hv : Submodule.span C (Set.range v) = ⊤ := by rwa [← hr]
  have hp : intrinsicSymmetricProjRestriction g k hk =
      intrinsicSymmetricProjRestriction b t ht ≫ intrinsicSymmetricProjRestriction f l hl := by
    rw [intrinsicSymmetricProjRestriction_comp f b l t hl ht hv]
    exact eval_congr hk hv hc h
  let _ : IsIso (intrinsicSymmetricProj_toBase B L) :=
    intrinsicSymmetricProj_toBase_isIso_of_rankOne e
  let _ : IsIso (intrinsicSymmetricProj_toBase C N) :=
    intrinsicSymmetricProj_toBase_isIso_of_rankOne e'
  have hTop :
      inv (intrinsicSymmetricProj_toBase C N) ≫ intrinsicSymmetricProjRestriction b t ht =
        Spec.map (CommRingCat.ofHom b) ≫ inv (intrinsicSymmetricProj_toBase B L) := by
    apply (cancel_mono (intrinsicSymmetricProj_toBase B L)).mp
    rw [Category.assoc, intrinsicSymmetricProjRestriction_over]
    simp
  unfold actualSymmetricProjEvaluation
  rw [hp, ← Category.assoc, hTop, Category.assoc]

/-- The rank-one line is generated whenever the image contains a unit. -/
theorem actualEvaluation_span_of_unit (v : M →ₛₗ[f] B) (m : M) (hm : IsUnit (v m)) :
    Submodule.span B (Set.range v) = ⊤ := by
  apply top_unique
  intro y _
  have he : (y * hm.unit.inv) • v m ∈ Submodule.span B (Set.range v) :=
    Submodule.smul_mem _ (y * hm.unit.inv) (Submodule.subset_span ⟨m,rfl⟩)
  rw [smul_eq_mul, mul_assoc, show hm.unit.inv * v m = 1 from hm.unit.inv_val, mul_one] at he
  exact he

/-- A unit change of coordinates on a line leaves the projective point unchanged. -/
theorem actualSymmetricProjEvaluation_rescale (l : M →ₛₗ[f] B)
    (hl : Submodule.span B (Set.range l) = ⊤) (g : A →+* C) (k : M →ₛₗ[g] C)
    (hk : Submodule.span C (Set.range k) = ⊤) (b : B →+* C) (u : C) (hu : IsUnit u)
    (hc : g = b.comp f) (h : ∀ m, k m = b (l m) * u) :
    actualSymmetricProjEvaluation g k hk (LinearEquiv.refl C C) =
      Spec.map (CommRingCat.ofHom b) ≫
        actualSymmetricProjEvaluation f l hl (LinearEquiv.refl B B) := by
  let t : B →ₛₗ[b] C := {
    toFun := fun x => b x * u
    map_add' := by intro x y; rw [map_add, add_mul]
    map_smul' := by intro x y; rw [smul_eq_mul, map_mul, smul_eq_mul, mul_assoc] }
  refine actualSymmetricProjEvaluation_change f l hl _ g k hk _ b t ?_ hc h
  apply actualEvaluation_span_of_unit b t 1
  change IsUnit (b 1 * u)
  rwa [map_one, one_mul]

end WP.AlgebraicGeometry
