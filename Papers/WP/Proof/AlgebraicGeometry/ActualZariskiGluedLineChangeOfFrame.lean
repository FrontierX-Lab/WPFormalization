import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineUnitGluing

/-! A unit change of frames identifies the actual glued modules on the same Zariski cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens)
    (u v : ∀ i j, Γ(X, O i ⊓ O j)) (c : ∀ i, Γ(X, O i)ˣ)

private abbrev res {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

private theorem res_res {U V W : X.Opens} (h : V ≤ U) (k : W ≤ V) (x : Γ(X, U)) :
    res k (res h x) = res (k.trans h) x := by
  change (X.presheaf.map (homOfLE k).op) ((X.presheaf.map (homOfLE h).op) x) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private abbrev window (V : X.Opens) (i : ι) := V ⊓ O i
private abbrev pair (V : X.Opens) (i j : ι) := V ⊓ (O i ⊓ O j)

private abbrev factor (V : X.Opens) (i : ι) : Γ(X, window O V i) :=
  res inf_le_right (c i : Γ(X, O i))

variable (h : ∀ i j, res inf_le_left (c i : Γ(X, O i)) * u i j =
  v i j * res inf_le_right (c j : Γ(X, O j)))

private def scaledSections (V : X.Opens) :
    Γ(actualZariskiGluedLine O u, V) →ₗ[Γ(X, V)] Γ(actualZariskiGluedLine O v, V) where
  toFun s := ⟨fun i => factor O c V i * s.val i, by
    intro i j
    let l : pair O V i j ≤ window O V i := inf_le_inf_left V inf_le_left
    let r : pair O V i j ≤ window O V j := inf_le_inf_left V inf_le_right
    let p : pair O V i j ≤ O i ⊓ O j := inf_le_right
    change res l (factor O c V i * s.val i) = res p (v i j) * res r (factor O c V j * s.val j)
    have hs : res l (s.val i) = res p (u i j) * res r (s.val j) := s.property i j
    have hi : res l (factor O c V i) = res p (res inf_le_left (c i : Γ(X, O i))) := by
      simp only [factor, res_res]
    have hj : res r (factor O c V j) = res p (res inf_le_right (c j : Γ(X, O j))) := by
      simp only [factor, res_res]
    have ht := congrArg (res p) (h i j)
    simp only [map_mul] at ht
    rw [map_mul, map_mul, hi, hj, hs, ← mul_assoc, ht, mul_assoc]⟩
  map_add' s t := Subtype.ext (funext fun i => mul_add (factor O c V i) (s.val i) (t.val i))
  map_smul' a s := by
    apply Subtype.ext
    funext i
    change factor O c V i * (res inf_le_left a * s.val i) =
      res inf_le_left a * (factor O c V i * s.val i)
    ac_rfl

include h in
private theorem inverse_change (i j : ι) :
    res inf_le_left (↑((c i)⁻¹ : Γ(X, O i)ˣ) : Γ(X, O i)) * v i j =
      u i j * res inf_le_right (↑((c j)⁻¹ : Γ(X, O j)ˣ) : Γ(X, O j)) := by
  let l : O i ⊓ O j ≤ O i := inf_le_left
  let r : O i ⊓ O j ≤ O j := inf_le_right
  let a : Γ(X, O i ⊓ O j)ˣ := Units.map (res l).toMonoidHom (c i)
  let b : Γ(X, O i ⊓ O j)ˣ := Units.map (res r).toMonoidHom (c j)
  have hh : a.val * u i j = v i j * b.val := h i j
  change a.inv * v i j = u i j * b.inv
  calc
    _ = a.inv * (v i j * b.val) * b.inv := by rw [mul_assoc, mul_assoc, b.val_inv, mul_one]
    _ = a.inv * (a.val * u i j) * b.inv := by rw [hh]
    _ = _ := by rw [← mul_assoc a.inv a.val, a.inv_val, one_mul]

private theorem factor_inverse (V : X.Opens) (i : ι) :
    factor O (fun i => (c i)⁻¹) V i * factor O c V i = 1 := by
  let r : window O V i ≤ O i := inf_le_right
  let a : Γ(X, window O V i)ˣ := Units.map (res r).toMonoidHom (c i)
  exact a.inv_val

private def sectionChangeIso (V : X.Opens) :
    Γ(actualZariskiGluedLine O u, V) ≃ₗ[Γ(X, V)] Γ(actualZariskiGluedLine O v, V) := by
  apply LinearEquiv.ofLinearMap (scaledSections O u v c h V)
    (scaledSections O v u (fun i => (c i)⁻¹) (inverse_change O u v c h) V)
  · ext s
    apply Subtype.ext
    funext i
    change factor O c V i * (factor O (fun i => (c i)⁻¹) V i * s.val i) = s.val i
    rw [← mul_assoc, mul_comm (factor O c V i), factor_inverse, one_mul]
  · ext s
    apply Subtype.ext
    funext i
    change factor O (fun i => (c i)⁻¹) V i * (factor O c V i * s.val i) = s.val i
    rw [← mul_assoc, factor_inverse, one_mul]

set_option maxRecDepth 2600 in
set_option maxHeartbeats 1400000 in
-- Compare the actual semilinear restriction on the two glued section modules.
/-- Multiplication by the prescribed local units identifies the two actual glued lines. -/
def actualZariskiGluedLineChangeOfFrame :
    actualZariskiGluedLine O u ≅ actualZariskiGluedLine O v :=
  (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimageIso <|
    PresheafOfModules.isoMk (fun V => (sectionChangeIso O u v c h V.unop).toModuleIso)
      (fun {V W} e => by
        apply ModuleCat.hom_ext
        ext s
        apply Subtype.ext
        funext i
        let rr := res (inf_le_inf_right (O i) e.unop.le)
        change factor O c W.unop i * rr (s.val i) = rr (factor O c V.unop i * s.val i)
        rw [map_mul]
        simp only [rr, factor, res_res])

end WP.AlgebraicGeometry
