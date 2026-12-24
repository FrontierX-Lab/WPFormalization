import Hatcher.VanKampen.BinaryVanKampen
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-! Extension of a monodromy homomorphism across an open disc.
Only loops on the overlap must have trivial image. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.GenuineChildCut.TightFill
open Set _root_.Topology Hatcher.VanKampen FundamentalGroup

variable {X Y Z G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [Group G]

theorem binary (U : Fin 2 → Set X) (x : X)
    (ho : ∀ i, IsOpen (U i)) (hc : univ ⊆ ⋃ i, U i)
    (hp : ∀ i, IsPathConnected (U i)) (hi : IsPathConnected (U 0 ∩ U 1))
    (hx : ∀ i, x ∈ U i) (f : CoverGroup U x hx 0 →* G)
    (hf : ∀ a, f (binaryOverlapMaps U x hx 0 a) = 1) :
    ∃ F : FundamentalGroup X x →* G, ∀ a, F (binaryCoverInclusion U x hx 0 a) = f a := by
  let k : ∀ i : Fin 2, CoverGroup U x hx i →* G := Fin.cases f (fun _ => 1)
  have hk : ∀ i : Fin 2, (k i).comp (binaryOverlapMaps U x hx i) = 1 := by
    intro i
    fin_cases i
    · exact MonoidHom.ext hf
    · exact MonoidHom.ext fun _ => rfl
  let e := pushoutEquivFundamentalGroup U x ho hc hp hi hx
  refine ⟨(Monoid.PushoutI.lift k 1 hk).comp e.symm.toMonoidHom, fun a => ?_⟩
  rw [← pushoutEquivFundamentalGroup_of U x ho hc hp hi hx 0, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, show pushoutEquivFundamentalGroup U x ho hc hp hi hx = e from rfl,
    e.symm_apply_apply, Monoid.PushoutI.lift_of]
  rfl

abbrev shift {x y : X} (p : Path x y) := fundamentalGroupMulEquivOfPath p

theorem map_shift (f : C(X, Y)) {x y : X} (p : Path x y) (a : FundamentalGroup X x) :
    map f y (shift p a) = shift (p.map f.continuous) (map f x a) := by
  unfold shift fundamentalGroupMulEquivOfPath map
  rw [CategoryTheory.Iso.conj_apply, CategoryTheory.Iso.conj_apply]
  erw [CategoryTheory.Functor.mapEnd_apply, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp]
  rfl

theorem map_comp (f : C(X, Y)) (g : C(Y, Z)) (x : X) (a : FundamentalGroup X x) :
    map g (f x) (map f x a) = map (g.comp f) x a := by
  induction a using Path.Homotopic.Quotient.ind with
  | _ a => rfl

theorem map_back (i : C(X, Y)) (j : C(Y, X)) (h : Function.LeftInverse j i)
    (x : X) (a : FundamentalGroup X x) : mapOfEq j (h x) (map i x a) = a := by
  rw [mapOfEq_apply]
  induction a using Path.Homotopic.Quotient.ind with
  | _ a =>
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    exact h (a t)

theorem map_surj (i : C(X, Y)) (hi : IsEmbedding i) (hs : Function.Surjective i)
    (x : X) (f : FundamentalGroup X x →* G) :
    ∃ g : FundamentalGroup Y (i x) →* G, ∀ a, g (map i x a) = f a := by
  let e := hi.toHomeomorphOfSurjective hs
  let J : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  have hl : Function.LeftInverse J i := e.symm_apply_apply
  exact ⟨f.comp (mapOfEq J (hl x)),
    fun a => congrArg f (map_back i J hl x a)⟩

theorem shift_cancel (f : C(X, Y)) {x y : X} (p : Path x y) (a : FundamentalGroup X y) :
    map f x ((shift p).symm a) = (shift (p.map f.continuous)).symm (map f y a) := by
  apply (shift (p.map f.continuous)).injective
  rw [← map_shift, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

end WP.V5.GenuineChildCut.TightFill
