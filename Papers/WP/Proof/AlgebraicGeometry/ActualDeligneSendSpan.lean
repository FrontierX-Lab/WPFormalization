import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSmoothDifferentials

/-! Test inverse-image maps on a generating set of local sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open TopologicalSpace

namespace Sections

variable {X Y : Scheme.{0}} {M : X.Modules} {N : Y.Modules}
    (f : Y ⟶ X) (a b : (Scheme.Modules.pullback f).obj M ⟶ N)


theorem send_span {U : X.Opens} {V : Y.Opens} (k : V ≤ f ⁻¹ᵁ U)
    (Z : Set Γ(M, U)) (hz : Submodule.span Γ(X, U) Z = ⊤)
    (he : ∀ z ∈ Z, send f a k z = send f b k z) :
    ∀ z : Γ(M, U), send f a k z = send f b k z := by
  let q := (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N
  let l (i : (Scheme.Modules.pullback f).obj M ⟶ N) := ((q i).val.app (op U)).hom
  let r := openModuleRestriction N k
  intro z
  have hm : z ∈ Submodule.span Γ(X, U) Z := hz.symm ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem x hx => exact he x hx
  | zero =>
    change r (l a 0) = r (l b 0)
    rw [map_zero (l a),map_zero (l b)]
  | add x y _ _ hx hy =>
    change r (l a x) = r (l b x) at hx
    change r (l a y) = r (l b y) at hy
    change r (l a (x + y)) = r (l b (x + y))
    rw [map_add,map_add (l b)]
    rw [map_add,map_add,hx,hy]
  | smul c x _ hx =>
    change r (l a x) = r (l b x) at hx
    change r (l a (c • x)) = r (l b (c • x))
    rw [map_smul (l a),map_smul (l b)]
    change r (f.app U c • (show Γ(N,f ⁻¹ᵁ U) from l a x)) =
      r (f.app U c • (show Γ(N,f ⁻¹ᵁ U) from l b x))
    rw [map_smulₛₗ,map_smulₛₗ,hx]

end Sections
end WP.AlgebraicGeometry.MarkedCurves.Deligne
