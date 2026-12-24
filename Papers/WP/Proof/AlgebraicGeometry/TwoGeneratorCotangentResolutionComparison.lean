import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Determinant comparison for two exact free resolutions of one cotangent module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix

namespace WP.AlgebraicGeometry

variable {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]

private abbrev V (B : Type) := Fin 2 → B
private abbrev line (v : V B) := LinearMap.toSpanSingleton B (V B) v

/-- The ordered wedge pairing of the two actual coordinates. -/
def rankTwoWedge (x v : V B) : B := x 0 * v 1 - x 1 * v 0

private def liftAcross (p q : V B →ₗ[B] M) (hq : Function.Surjective q) : V B →ₗ[B] V B :=
  (Pi.basisFun B (Fin 2)).constr B fun i => (hq (p (Pi.basisFun B (Fin 2) i))).choose

private theorem liftAcross_apply (p q : V B →ₗ[B] M) (hq : Function.Surjective q) (x : V B) :
    q (liftAcross p q hq x) = p x := by
  have h : q.comp (liftAcross p q hq) = p := by
    apply (Pi.basisFun B (Fin 2)).ext
    intro i
    rw [LinearMap.comp_apply, liftAcross, Module.Basis.constr_basis]
    exact (hq (p (Pi.basisFun B (Fin 2) i))).choose_spec
  exact DFunLike.congr_fun h x

private abbrev commonKernel (p q : V B →ₗ[B] M) :=
  LinearMap.ker (p.comp (LinearMap.fst B (V B) (V B)) - q.comp (LinearMap.snd B (V B) (V B)))

private theorem commonKernel_mem (p q : V B →ₗ[B] M) (z : V B × V B) :
    z ∈ commonKernel p q ↔ p z.1 = q z.2 := by
  change p z.1 - q z.2 = 0 ↔ _
  exact sub_eq_zero

private def commonKernelSwap (p q : V B →ₗ[B] M) : commonKernel p q ≃ₗ[B] commonKernel q p where
  toFun z := ⟨z.val.swap, (commonKernel_mem q p _).mpr ((commonKernel_mem p q _).mp z.property).symm⟩
  invFun z := ⟨z.val.swap, (commonKernel_mem p q _).mpr ((commonKernel_mem q p _).mp z.property).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def commonKernelFrame (p q : V B →ₗ[B] M) (hq : Function.Surjective q) (w : V B)
    (hw : Function.Injective (line w)) (hqw : q.ker = LinearMap.range (line w)) :
    (B × V B) ≃ₗ[B] commonKernel p q := by
  let f := liftAcross p q hq
  let r : B × V B →ₗ[B] V B := LinearMap.snd B B (V B)
  let k : B × V B →ₗ[B] B := LinearMap.fst B B (V B)
  let j : B × V B →ₗ[B] V B × V B := r.prod (f.comp r + (line w).comp k)
  have hq₀ (t : B) : q (t • w) = 0 := by
    have ht : line w t ∈ q.ker := hqw.symm ▸ LinearMap.mem_range_self (line w) t
    exact ht
  let L := j.codRestrict (commonKernel p q) fun z => (commonKernel_mem p q _).mpr (by
    change p z.2 = q (f z.2 + z.1 • w)
    rw [map_add, liftAcross_apply, hq₀, add_zero])
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro z z' h
    have he := congrArg Subtype.val h
    change (z.2, f z.2 + z.1 • w) = (z'.2, f z'.2 + z'.1 • w) at he
    have hz := congrArg Prod.fst he
    have hz' := congrArg Prod.snd he
    change z.2 = z'.2 at hz
    change f z.2 + z.1 • w = f z'.2 + z'.1 • w at hz'
    apply Prod.ext _ hz
    rw [hz] at hz'
    exact hw (add_left_cancel hz')
  · intro z
    have he := (commonKernel_mem p q z.val).mp z.property
    have hDiff : z.val.2 - f z.val.1 ∈ LinearMap.range (line w) := by
      rw [← hqw]
      change q (z.val.2 - f z.val.1) = 0
      rw [map_sub, liftAcross_apply, he, sub_self]
    obtain ⟨t, ht⟩ := hDiff
    refine ⟨(t, z.val.1), Subtype.ext (Prod.ext rfl ?_)⟩
    change f z.val.1 + t • w = z.val.2
    exact (eq_sub_iff_add_eq'.mp ht)

private theorem commonKernelFrame_apply (p q : V B →ₗ[B] M) (hq : Function.Surjective q) (w : V B)
    (hw : Function.Injective (line w)) (hqw : q.ker = LinearMap.range (line w)) (z : B × V B) :
    (commonKernelFrame p q hq w hw hqw z).val = (z.2, liftAcross p q hq z.2 + z.1 • w) :=
  rfl

private def scalarPlusPlane : (B × V B) ≃ₗ[B] (Fin 3 → B) where
  toFun z := Fin.cons z.1 z.2
  invFun v := (v 0, Fin.tail v)
  left_inv z := by ext <;> simp
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' z w := by ext i; fin_cases i <;> rfl
  map_smul' b z := by ext i; fin_cases i <;> rfl

private theorem detPlaneColumns (z : Fin 3 → Fin 3 → B) :
    (Pi.basisFun B (Fin 3)).det z = Matrix.det (fun i j => z j i) := by
  rw [Module.Basis.det_apply]
  congr 1

/-- The wedge functionals from any two exact rank-one/rank-two presentations
of the same module compare by a unit on the entire common coefficient ring. -/
theorem exists_wedgeComparisonUnit_of_commonCokernel
    (p q : V B →ₗ[B] M) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (v w : V B) (hv : Function.Injective (line v)) (hw : Function.Injective (line w))
    (hpv : p.ker = LinearMap.range (line v)) (hqw : q.ker = LinearMap.range (line w)) :
    ∃ u : Bˣ, ∀ x y, p x = q y → rankTwoWedge y w = (u : B) * rankTwoWedge x v := by
  let l := commonKernelFrame p q hq w hw hqw
  let r := commonKernelFrame q p hp v hv hpv
  let f := liftAcross p q hq
  let g := liftAcross q p hp
  let T := l ≪≫ₗ commonKernelSwap p q ≪≫ₗ r.symm
  have htRight (z : B × V B) : (T z).2 = f z.2 + z.1 • w := by
    exact congrArg (fun c => c.val.1) (r.apply_symm_apply (commonKernelSwap p q (l z)))
  have htLeft (z : B × V B) : g (T z).2 + (T z).1 • v = z.2 := by
    exact congrArg (fun c => c.val.2) (r.apply_symm_apply (commonKernelSwap p q (l z)))
  let U : (Fin 3 → B) ≃ₗ[B] (Fin 3 → B) := scalarPlusPlane.symm ≪≫ₗ T ≪≫ₗ scalarPlusPlane
  have hvq : q (f v) = 0 := by
    rw [liftAcross_apply]
    have h : line v 1 ∈ p.ker := hpv.symm ▸ LinearMap.mem_range_self (line v) 1
    simpa using h
  have hvf : f v ∈ q.ker := hvq
  rw [hqw] at hvf
  obtain ⟨t, ht⟩ := hvf
  change t • w = f v at ht
  let s := -(T (1, 0)).1
  have hOne : (T (1, 0)).2 = w := by simpa only [f.map_zero, one_smul, zero_add] using htRight (1, 0)
  have hS : g w = s • v := by
    have hh := htLeft (1, 0)
    rw [hOne] at hh
    change g w + (T (1, 0)).1 • v = 0 at hh
    exact (eq_neg_of_add_eq_zero_left hh).trans (neg_smul _ _).symm
  have hV : (T (0, v)).2 = t • w := by
    simpa only [zero_smul, add_zero, ← ht] using htRight (0, v)
  have hTop : (T (0, v)).1 = 1 - t * s := by
    apply hv
    have hh := htLeft (0, v)
    rw [hV, map_smul, hS, smul_smul] at hh
    change (t * s) • v + (T (0, v)).1 • v = v at hh
    change (T (0, v)).1 • v = (1 - t * s) • v
    rw [sub_smul, one_smul]
    exact (eq_sub_iff_add_eq').mpr hh
  refine ⟨-(LinearEquiv.det U), ?_⟩
  intro x y hxy
  have hy : y - f x ∈ LinearMap.range (line w) := by
    rw [← hqw]
    change q (y - f x) = 0
    rw [map_sub, liftAcross_apply, hxy, sub_self]
  obtain ⟨b, hb⟩ := hy
  change b • w = y - f x at hb
  have hWedge : rankTwoWedge y w = rankTwoWedge (f x) w := by
    rw [show y = f x + b • w by exact (eq_sub_iff_add_eq'.mp hb).symm]
    simp only [rankTwoWedge, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  let cols : Fin 3 → Fin 3 → B := fun i => scalarPlusPlane (![ (1, 0), (0, x), (0, v) ] i)
  have hD := (Pi.basisFun B (Fin 3)).det_comp U.toLinearMap cols
  rw [detPlaneColumns, detPlaneColumns] at hD
  have hTx : (T (0, x)).2 = f x := by simpa only [zero_smul, add_zero] using htRight (0, x)
  have hIn : Matrix.det (fun i j => cols j i) = rankTwoWedge x v := by
    rw [Matrix.det_fin_three]
    change 1 * x 0 * v 1 - 1 * v 0 * x 1 - 0 * 0 * v 1 + 0 * v 0 * 0 +
      0 * 0 * x 1 - 0 * x 0 * 0 = _
    simp only [rankTwoWedge]
    ring
  have hOut : Matrix.det (fun i j => (U.toLinearMap ∘ cols) j i) = -rankTwoWedge (f x) w := by
    rw [Matrix.det_fin_three]
    change (T (1, 0)).1 * (T (0, x)).2 0 * (T (0, v)).2 1 -
      (T (1, 0)).1 * (T (0, v)).2 0 * (T (0, x)).2 1 -
      (T (0, x)).1 * (T (1, 0)).2 0 * (T (0, v)).2 1 +
      (T (0, x)).1 * (T (0, v)).2 0 * (T (1, 0)).2 1 +
      (T (0, v)).1 * (T (1, 0)).2 0 * (T (0, x)).2 1 -
      (T (0, v)).1 * (T (0, x)).2 0 * (T (1, 0)).2 1 = _
    rw [hOne, hTx, hV, hTop, show (T (1, 0)).1 = -s by simp [s]]
    simp only [rankTwoWedge, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hIn, hOut] at hD
  rw [hWedge, Units.val_neg, LinearEquiv.coe_det, neg_mul, ← hD, neg_neg]

end WP.AlgebraicGeometry
