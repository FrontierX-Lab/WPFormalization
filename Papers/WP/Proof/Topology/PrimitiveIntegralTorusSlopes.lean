import Papers.WP.Proof.Topology.PrimitiveIntegralSlopePaths
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Algebra.Group.ZPow
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Tactic.Module

/-! Explicit simple flat torus circles for the primitive integral slopes.
Adjacent slope circles meet at one exact point at any affine offsets. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.Topology

abbrev IntegralSlopeTorus := UnitAddCircle × UnitAddCircle

/-- An affine circle with the specified oriented primitive slope. -/
def PrimitiveIntegralSlope.torusCircle (u : PrimitiveIntegralSlope) (p : IntegralSlopeTorus)
    (s : UnitAddCircle) : IntegralSlopeTorus :=
  p + (u.val.1 • s, u.val.2 • s)

theorem PrimitiveIntegralSlope.torusCircle_continuous
    (u : PrimitiveIntegralSlope) (p : IntegralSlopeTorus) :
    Continuous (u.torusCircle p) :=
  continuous_const.add ((continuous_zsmul u.val.1).prodMk (continuous_zsmul u.val.2))

/-- The exact period circle has no multiple cover by Bézout primitivity. -/
theorem PrimitiveIntegralSlope.torusCircle_injective
    (u : PrimitiveIntegralSlope) (p : IntegralSlopeTorus) :
    Function.Injective (u.torusCircle p) := by
  intro s t h
  change p + (u.val.1 • s, u.val.2 • s) = p + (u.val.1 • t, u.val.2 • t) at h
  have he := add_left_cancel h
  obtain ⟨a,b,hab⟩ := u.property
  have hMul (x : UnitAddCircle) :
      x = a • (u.val.1 • x) + b • (u.val.2 • x) := by
    rw [smul_smul,smul_smul,← add_smul,hab,one_smul]
  exact (hMul s).trans ((congrArg (fun z : IntegralSlopeTorus => a • z.1 + b • z.2) he).trans
    (hMul t).symm)

private def determinant (u v : PrimitiveIntegralSlope) : ℤ :=
  u.val.1 * v.val.2 - u.val.2 * v.val.1

private theorem determinant_square {u v : PrimitiveIntegralSlope} (h : u.Adjacent v) :
    determinant u v * determinant u v = 1 :=
  (Int.natAbs_eq_iff_mul_self_eq).mp (show (determinant u v).natAbs = (1 : ℤ).natAbs from h)

/-- A pair of oriented primitive circumferences with adjacent slopes
has a unique pair of intersection parameters for any two translations. -/
theorem PrimitiveIntegralSlope.torusCircle_adjacent_unique_intersection_parameters
    {u v : PrimitiveIntegralSlope} (h : u.Adjacent v) (p q : IntegralSlopeTorus) :
    ∃! st : UnitAddCircle × UnitAddCircle, u.torusCircle p st.1 = v.torusCircle q st.2 := by
  let a := u.val.1
  let b := u.val.2
  let c := v.val.1
  let d := v.val.2
  let e := determinant u v
  let w := q - p
  let s := e • (d • w.1 - c • w.2)
  let t := e • (b • w.1 - a • w.2)
  have hdet : a*d-b*c = e := rfl
  have hSquare : e*e = 1 := determinant_square h
  have command (x y : UnitAddCircle) :
      u.torusCircle p x = v.torusCircle q y ↔ a • x - c • y = w.1 ∧ b • x - d • y = w.2 := by
    change p + (a • x,b • x) = q + (c • y,d • y) ↔ _
    have hSub : (a • x,b • x) - (c • y,d • y) = q - p ↔
        p + (a • x,b • x) = q + (c • y,d • y) := by
      constructor
      · intro he
        calc
          p + (a • x,b • x) = ((a • x,b • x) - (c • y,d • y)) + (p + (c • y,d • y)) := by
            abel
          _ = q + (c • y,d • y) := by rw [he]; abel
      · intro he
        calc
          (a • x,b • x) - (c • y,d • y) =
              (p + (a • x,b • x)) - (p + (c • y,d • y)) := by abel
          _ = q - p := by rw [he]; abel
    rw [← hSub]
    exact Prod.ext_iff
  have hOne : a • s - c • t = w.1 := calc
    _ = (e*(a*d-b*c)) • w.1 := by dsimp only [s,t]; module
    _ = w.1 := by rw [hdet,hSquare,one_smul]
  have hTwo : b • s - d • t = w.2 := calc
    _ = (e*(a*d-b*c)) • w.2 := by dsimp only [s,t]; module
    _ = w.2 := by rw [hdet,hSquare,one_smul]
  refine ⟨(s,t),(command s t).mpr ⟨hOne,hTwo⟩,?_⟩
  rintro ⟨x,y⟩ hxy
  obtain ⟨hx,hy⟩ := (command x y).mp hxy
  apply Prod.ext
  · change x = s
    calc
      x = (e*(a*d-b*c)) • x := by rw [hdet,hSquare,one_smul]
      _ = e • (d • (a • x-c • y)-c • (b • x-d • y)) := by module
      _ = s := by rw [hx,hy]
  · change y = t
    calc
      y = (e*(a*d-b*c)) • y := by rw [hdet,hSquare,one_smul]
      _ = e • (b • (a • x-c • y)-a • (b • x-d • y)) := by module
      _ = t := by rw [hx,hy]

/-- Adjacent primitive affine circles have exactly one common point on
the precise period torus. -/
theorem PrimitiveIntegralSlope.torusCircle_adjacent_intersection
    {u v : PrimitiveIntegralSlope} (h : u.Adjacent v) (p q : IntegralSlopeTorus) :
    ∃ x, range (u.torusCircle p) ∩ range (v.torusCircle q) = {x} := by
  obtain ⟨⟨s,t⟩,he,hu⟩ :=
    PrimitiveIntegralSlope.torusCircle_adjacent_unique_intersection_parameters h p q
  refine ⟨u.torusCircle p s,?_⟩
  ext x
  constructor
  · rintro ⟨⟨a,rfl⟩,b,hb⟩
    have hp := congrArg Prod.fst (hu (a,b) hb.symm)
    exact mem_singleton_iff.mpr (congrArg (u.torusCircle p) hp)
  · intro hx
    obtain rfl := mem_singleton_iff.mp hx
    exact ⟨mem_range_self _,t,he.symm⟩

end WP.Topology
