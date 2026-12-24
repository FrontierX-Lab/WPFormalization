import Papers.WP.Proof.External.Classical.ActualTwistedClosedIdealCuts
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineOpenPowerMultiplication

/-! Bilinear multiplication of framed line powers on the original scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.ModuleHomSheaf WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves

namespace WP.NefFoundations.NativeCuts

variable {X : Scheme.{0}} (L : X.Modules) {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

local notation "P" => columnPower L O F
local notation "E" => actualFramedLinePower_overFrame L O F

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev res {V W : X.Opens} (h : W ≤ V) := openCoefficientRestriction (X := X) h

set_option maxHeartbeats 1200000 in
-- Each linearity identity is checked in all components of a compatible tuple.
/-- The actual multiplication on arbitrary opens is bilinear. -/
def powerBilinear (d e : ℕ) (V : X.Opens) :
    Γ(P d, V) →ₗ[Γ(X, V)] Γ(P e, V) →ₗ[Γ(X, V)] Γ(P (d + e), V) where
  toFun s := {
    toFun t := actualZariskiLineOpenPowerSection_mul O (u L O F) s t
    map_add' t v := by
      apply Subtype.ext
      funext i
      change s.val i * (t.val i + v.val i) = s.val i * t.val i + s.val i * v.val i
      exact mul_add _ _ _
    map_smul' r t := by
      apply Subtype.ext
      funext i
      let ρ := res (inf_le_left : V ⊓ O i ≤ V)
      change s.val i * (ρ r * t.val i) = ρ r * (s.val i * t.val i)
      exact mul_left_comm _ _ _ }
  map_add' s t := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext i
    change (s.val i + t.val i) * v.val i = s.val i * v.val i + t.val i * v.val i
    exact add_mul _ _ _
  map_smul' r s := by
    apply LinearMap.ext
    intro t
    apply Subtype.ext
    funext i
    let ρ := res (inf_le_left : V ⊓ O i ≤ V)
    change (ρ r * s.val i) * t.val i = ρ r * (s.val i * t.val i)
    exact mul_assoc _ _ _

/-- The bilinear product commutes with all restrictions. -/
theorem powerBilinear_res (d e : ℕ) {U V : X.Opens} (h : V ≤ U)
    (s : Γ(P d, U)) (t : Γ(P e, U)) :
    (P (d + e)).presheaf.map (homOfLE h).op (powerBilinear L O F d e U s t) =
      powerBilinear L O F d e V ((P d).presheaf.map (homOfLE h).op s)
        ((P e).presheaf.map (homOfLE h).op t) :=
  actualZariskiLineOpenPowerSection_mul_restrict O (u L O F) h s t

/-- On a subopen of a frame the coefficient of the product is the
product of its two original coefficients. -/
theorem powerBilinear_frame {V : X.Opens} {i : ι} (h : V ≤ O i) (d e : ℕ)
    (s : Γ(P d, V)) (t : Γ(P e, V)) :
    actualOpenFrameSections (E (d + e) i) h (powerBilinear L O F d e V s t) =
      actualOpenFrameSections (E d i) h s * actualOpenFrameSections (E e i) h t := by
  let ρ := res (le_inf le_rfl h : V ≤ V ⊓ O i)
  change ρ (s.val i * t.val i) = ρ (s.val i) * ρ (t.val i)
  exact map_mul _ _ _

end WP.NefFoundations.NativeCuts
