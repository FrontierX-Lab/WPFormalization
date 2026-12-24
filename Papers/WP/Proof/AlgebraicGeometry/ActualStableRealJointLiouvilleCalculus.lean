import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleDerivative

/-! Elementary Wirtinger calculus for logarithmic densities and their conjugates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped ComplexConjugate
namespace Liouville
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


variable {f g h : E → ℂ} {x : E}

def cc (f : E → ℂ) : E → ℂ := fun y => conj (f y)

theorem dz_add (a : E × E) (hf : SmoothAt f x) (hg : SmoothAt g x) :
    dz a (f + g) x = dz a f x + dz a g x := by
  simp only [dz,rd,fderiv_add (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)),
    _root_.add_apply]
  ring

theorem dz_cc (a : E × E) (hf : SmoothAt f x) :
    dz a (cc f) x = conj (dz (mirror a) f x) := by
  have hd := (Complex.conjCLE.hasFDerivAt.comp x
    (hf.differentiableAt (by simp)).hasFDerivAt).fderiv
  change fderiv ℝ (cc f) x = _ at hd
  have h2 : conj (2 : ℂ) = 2 := by rw [show (2 : ℂ) = 1+1 by norm_num,map_add,map_one]
  simp [dz,mirror,rd,hd,h2]
  ring

omit [NormedSpace ℝ E] in
theorem mirror_mirror (a : E × E) : mirror (mirror a) = a := by simp [mirror]

theorem dz_germ (a : E × E) (h : f =ᶠ[𝓝 x] g) : dz a f =ᶠ[𝓝 x] dz a g :=
  h.eventuallyEq_nhds.mono fun _ he => dz_congr he a

theorem dz_prod_congr (a : E × E) (hf : SmoothAt f x) (hg : SmoothAt g x)
    (he : f * g =ᶠ[𝓝 x] h) : dz a h x = dz a f x * g x + f x * dz a g x :=
  (dz_congr he.symm a).trans (dz_mul a hf hg)

theorem exp_smooth (hf : SmoothAt f x) : SmoothAt (fun y => Complex.exp (f y)) x :=
  hf.cexp

theorem dz_exp_again (a b : E × E) (hf : ∀ᶠ y in 𝓝 x, SmoothAt f y) :
    dz a (dz b (fun y => Complex.exp (f y))) x =
      Complex.exp (f x) * (dz a f x * dz b f x + dz a (dz b f) x) := by
  have he : dz b (fun y => Complex.exp (f y)) =ᶠ[𝓝 x] (fun y => Complex.exp (f y)) * dz b f :=
    hf.mono fun y hy => dz_exp b hy
  have hx := hf.self_of_nhds
  rw [dz_congr he, dz_mul a (exp_smooth hx) (dz_smooth hx b), dz_exp a hx]
  ring

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
