import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSectionImage
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGroundCoordinate

/-! Local coordinate comparison for a commutative square of actual line inclusions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite

namespace Coefficients

variable {X Y : Scheme.{0}} {M M' : X.Modules} {N N' : Y.Modules}
    {ι κ μ ν : Type} (O : ι → X.Opens) (F : Frames M O)
    (P : κ → X.Opens) (G : Frames M' P)
    (f : Y ⟶ X) (b : (Scheme.Modules.pullback f).obj M ≅ N)
    (c : (Scheme.Modules.pullback f).obj M' ≅ N')
    (T : μ → Y.Opens) (H : Frames N T)
    (Q : ν → Y.Opens) (J : Frames N' Q)
    (hO : iSup O = ⊤) (hP : iSup P = ⊤) (hT : iSup T = ⊤) (hQ : iSup Q = ⊤)
    (a : M ⟶ M') (u : N ⟶ N')
    (e : (Scheme.Modules.pullback f).map a ≫ c.hom = b.hom ≫ u)
    {i : ι} {j : κ} {r : μ} {s : ν} {U : X.Opens} {V : Y.Opens}
    (hi : U ≤ O i) (hj : U ≤ P j) (k : V ≤ f ⁻¹ᵁ U) (hr : V ≤ T r) (hs : V ≤ Q s)

def entry : Γ(X,U) :=
  openCoefficientRestriction (le_inf hi hj)
    (value (joint O P) (jointLeft O F P) (jointRight O P G) a (i,j))

theorem entry_read (z : Γ(M,U)) :
    actualOpenFrameSections (G j) hj (a.app U z) =
      entry O F P G a hi hj * actualOpenFrameSections (F i) hi z :=
  read (joint O P) (jointLeft O F P) (jointRight O P G) a (i := (i,j)) (le_inf hi hj) z

include e in
theorem entry_square :
    entry T H Q J u hr hs * (multiplier O F f b hO T H hi k hr : Γ(Y,V)) =
      (multiplier P G f c hP Q J hj k hs : Γ(Y,V)) * f.appLE U V k (entry O F P G a hi hj) := by
  let z := (actualOpenFrameSections (F i) hi).symm 1
  have hz : actualOpenFrameSections (F i) hi z = 1 :=
    (actualOpenFrameSections (F i) hi).apply_symm_apply 1
  have he := congrArg (actualOpenFrameSections (J s) hs) (image_natural f b c a u e k z)
  rw [entry_read T H Q J u hr hs, image_read O F f b hO T H hi k hr,
    image_read P G f c hP Q J hj k hs, entry_read O F P G a hi hj,
    hz, mul_one, map_one, mul_one] at he
  exact he

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
