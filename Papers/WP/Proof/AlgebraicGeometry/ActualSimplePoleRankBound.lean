import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSimultaneousSimplePoles
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilPositiveDifference

/-! Linear growth of matching pairs with poles on a fixed simple divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.BoundedPole

open PencilLift

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}

private theorem step {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module K M] [Module K N] [Module K P] [Module.Finite K M] [Module.Finite K P]
    (i : M →ₗ[K] N) (j : N →ₗ[K] P) (h : j.ker ≤ i.range) :
    Module.Finite K N ∧ Module.finrank K N ≤ Module.finrank K M + Module.finrank K P := by
  let : Module.Finite K j.ker :=
    Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)
  let : _root_.IsNoetherian K N :=
    isNoetherian_of_range_eq_ker j.ker.subtype j j.ker.range_subtype
  have hk := (Submodule.finrank_mono h).trans (LinearMap.finrank_range_le i)
  have hj := Submodule.finrank_le j.range
  have hn := j.finrank_range_add_finrank_ker
  exact ⟨inferInstance, by omega⟩

private theorem ground_pair (hc : Function.Surjective (affineGroundConstantsTop q))
    {U V : X.Opens} (h : U ⊔ V = ⊤) (a : Γ(X, U)) (b : Γ(X, V))
    (he : left U V a = right U V b) :
    ∃ c, affineGroundConstants q U c = a ∧ affineGroundConstants q V c = b := by
  let O : Bool → X.Opens | false => U | true => V
  let s : ∀ i, Γ(X, O i) | false => a | true => b
  have hs : TopCat.Presheaf.IsCompatible (structureAb X).obj O s := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact he
    · have hd := congrArg (actualPoleRestrict (show V ⊓ U ≤ U ⊓ V from (inf_comm V U).le)) he
      change actualPoleRestrict (inf_comm V U).le (actualPoleRestrict inf_le_left a) =
        actualPoleRestrict (inf_comm V U).le (actualPoleRestrict inf_le_right b) at hd
      rw [actualPoleRestrict_comp, actualPoleRestrict_comp] at hd
      exact hd.symm
    · rfl
  obtain ⟨x, hx, -⟩ := TopCat.Sheaf.existsUnique_gluing' (structureAb X) O ⊤
    (fun _ => homOfLE le_top) (by simp only [iSup_bool_eq, O, sup_comm V, h, le_refl]) s hs
  obtain ⟨c,rfl⟩ := hc x
  have hr (W : X.Opens) :
      actualPoleRestrict (show W ≤ ⊤ from le_top) (affineGroundConstantsTop q c) =
        affineGroundConstants q W c := by
    change (affineGroundConstantsTop q ≫ actualPoleRestrict _) c = _
    rw [affineGroundConstantsTop, Category.assoc]
    rfl
  exact ⟨c, (hr _).symm.trans (hx false), (hr _).symm.trans (hx true)⟩

namespace SimpleChart

variable (C : SimpleChart q)

theorem unit : IsUnit (left C.U C.V C.t) := by
  change IsUnit (actualPoleRestrict (show C.U ⊓ C.V ≤ C.U from inf_le_left) C.t)
  rw [← actualPoleRestrict_comp C.basic.ge (X.basicOpen_le C.t)]
  exact (X.toRingedSpace.isUnit_res_basicOpen C.t).map (actualPoleRestrict C.basic.ge).hom

local instance algU : Algebra K Γ(X, C.U) :=
  (affineGroundConstants q C.U).hom.toAlgebra
local instance algV : Algebra K Γ(X, C.V) :=
  (affineGroundConstants q C.V).hom.toAlgebra

/-- Matching functions in the affine pole chart and on the pole complement. -/
def pairs (k : ℕ) : Submodule K (Γ(X, C.U) × Γ(X, C.V)) where
  carrier := {p | left C.U C.V p.1 = left C.U C.V C.t ^ k * right C.U C.V p.2}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change left C.U C.V (a.1 + b.1) = _ * right C.U C.V (a.2 + b.2)
    rw [map_add, map_add, mul_add, ha, hb]
  smul_mem' := by
    intro c a ha
    change left C.U C.V (affineGroundConstants q C.U c * a.1) =
      _ * right C.U C.V (affineGroundConstants q C.V c * a.2)
    rw [map_mul, map_mul, ha]
    have h₁ : left C.U C.V (affineGroundConstants q C.U c) =
        affineGroundConstants q _ c :=
      ConcreteCategory.congr_hom (affineGroundConstants_restrict q inf_le_left) c
    have h₂ : right C.U C.V (affineGroundConstants q C.V c) =
        affineGroundConstants q _ c :=
      ConcreteCategory.congr_hom (affineGroundConstants_restrict q inf_le_right) c
    rw [h₁, h₂, mul_left_comm]

private def up (k : ℕ) : C.pairs k →ₗ[K] C.pairs (k + 1) where
  toFun x := ⟨(C.t * x.val.1, x.val.2), by
    change left C.U C.V (C.t * x.val.1) = left C.U C.V C.t ^ (k + 1) * right C.U C.V x.val.2
    rw [map_mul, x.property, pow_succ', mul_assoc]⟩
  map_add' _ _ := Subtype.ext (Prod.ext (mul_add _ _ _) rfl)
  map_smul' a x := Subtype.ext (Prod.ext (mul_left_comm C.t (affineGroundConstants q C.U a)
    x.val.1) rfl)

private def evaluate (k : ℕ) : C.pairs k →ₗ[K] IrreducibleComponent X → K where
  toFun x i := C.ε i x.val.1
  map_add' x y := funext fun i => map_add (C.ε i) x.val.1 y.val.1
  map_smul' a x := by
    funext i
    change C.ε i (affineGroundConstants q C.U a * x.val.1) = a * C.ε i x.val.1
    rw [map_mul, C.ground]

private theorem kernel (k : ℕ) : (C.evaluate (k + 1)).ker ≤ (C.up k).range := by
  intro x hx
  obtain ⟨b,hb⟩ := C.divides x.val.1 (fun i => congrFun (LinearMap.mem_ker.mp hx) i)
  have hh : left C.U C.V b = left C.U C.V C.t ^ k * right C.U C.V x.val.2 := by
    apply C.unit.mul_left_cancel
    rw [← map_mul, ← hb, x.property, pow_succ', mul_assoc]
  exact ⟨⟨(b,x.val.2),hh⟩, Subtype.ext (Prod.ext hb.symm rfl)⟩

private theorem zero (hc : Function.Surjective (affineGroundConstantsTop q)) :
    Module.Finite K (C.pairs 0) ∧ Module.finrank K (C.pairs 0) ≤ 1 := by
  let e : C.pairs 0 := ⟨(1,1), by simp [pairs]⟩
  let f := LinearMap.toSpanSingleton K (C.pairs 0) e
  have h : Function.Surjective f := by
    intro x
    have hx := x.property
    change left C.U C.V x.val.1 = left C.U C.V C.t ^ 0 * right C.U C.V x.val.2 at hx
    rw [pow_zero, one_mul] at hx
    obtain ⟨c, h₁, h₂⟩ := ground_pair hc C.cover _ _ hx
    refine ⟨c, Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact (mul_one _).trans h₁
    · exact (mul_one _).trans h₂
  exact ⟨Module.Finite.of_surjective f h, by
    simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_surjective h⟩

/-- Each new allowed order costs at most one scalar per irreducible component. -/
theorem rank_pairs [Finite (IrreducibleComponent X)]
    (hc : Function.Surjective (affineGroundConstantsTop q)) (k : ℕ) :
    Module.Finite K (C.pairs k) ∧
      Module.finrank K (C.pairs k) ≤ 1 + k * Nat.card (IrreducibleComponent X) := by
  classical
  let : Fintype (IrreducibleComponent X) := Fintype.ofFinite _
  induction k with
  | zero => simpa only [zero_mul, add_zero] using C.zero hc
  | succ k ih =>
    let _ := ih.1
    obtain ⟨hf, hr⟩ := step (C.up k) (C.evaluate (k + 1)) (C.kernel k)
    rw [Module.finrank_pi, ← Nat.card_eq_fintype_card] at hr
    rw [Nat.succ_mul, ← add_assoc]
    exact ⟨hf, hr.trans (Nat.add_le_add_right ih.2 _)⟩

end SimpleChart

end WP.AlgebraicGeometry.MarkedCurves.BoundedPole
