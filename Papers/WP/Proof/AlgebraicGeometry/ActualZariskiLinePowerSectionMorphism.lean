import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineOpenPowerMultiplication

/-! A genuine section defines a multiplication morphism of original line powers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev power (d : ℕ) := actualZariskiGluedLine O (fun i j => u i j ^ d)
private abbrev res {V W : X.Opens} (h : W ≤ V) := openCoefficientRestriction (X := X) h

private def mulLinear {V : X.Opens} {d e : ℕ} (t : Γ(power O u e, V)) :
    Γ(power O u d, V) →ₗ[Γ(X, V)] Γ(power O u (d + e), V) where
  toFun s := actualZariskiLineOpenPowerSection_mul O u s t
  map_add' a b := by
    apply Subtype.ext
    funext i
    change (a.val i + b.val i) * t.val i = a.val i * t.val i + b.val i * t.val i
    exact add_mul _ _ _
  map_smul' r a := by
    apply Subtype.ext
    funext i
    let ρ := res (inf_le_left : V ⊓ O i ≤ V)
    change (ρ r * a.val i) * t.val i = ρ r * (a.val i * t.val i)
    exact mul_assoc _ _ _

set_option maxHeartbeats 900000 in
-- Naturality uses the compatible coefficient tuples on both actual opens.
/-- Multiplication by the restrictions of one actual global section. -/
def actualZariskiLinePower_mulBySection {d e : ℕ} (t : Γ(power O u e, ⊤)) :
    power O u d ⟶ power O u (d + e) where
  val.app V := ModuleCat.ofHom (mulLinear O u (d := d)
    (openModuleRestriction (power O u e) (show V.unop ≤ ⊤ from le_top) t))
  val.naturality {V W} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    let h : W.unop ≤ V.unop := f.unop.le
    apply Subtype.ext
    funext i
    let ρ := res (inf_le_inf_right (O i) h)
    let σ := res (inf_le_inf_right (O i) (show V.unop ≤ (⊤ : X.Opens) from le_top))
    let τ := res (inf_le_inf_right (O i) (show W.unop ≤ (⊤ : X.Opens) from le_top))
    change ρ (a.val i) * τ (t.val i) = ρ (a.val i * σ (t.val i))
    rw [map_mul ρ]
    exact congrArg (ρ (a.val i) * ·) (congrArg
      (fun e : Γ(X, (⊤ : X.Opens) ⊓ O i) →+* Γ(X, W.unop ⊓ O i) => e (t.val i))
      (openCoefficientRestriction_trans (inf_le_inf_right (O i) le_top)
        (inf_le_inf_right (O i) h)))

/-- The morphism multiplies exactly the literal open coefficients. -/
theorem actualZariskiLinePower_mulBySection_app_val {d e : ℕ}
    (t : Γ(power O u e, ⊤)) (V : X.Opens) (s : Γ(power O u d, V)) (i : ι) :
    (Scheme.Modules.Hom.app (actualZariskiLinePower_mulBySection O u t) V s).val i =
      s.val i * res (inf_le_inf_right (O i) (show V ≤ (⊤ : X.Opens) from le_top)) (t.val i) :=
  rfl

end WP.AlgebraicGeometry.MarkedCurves
