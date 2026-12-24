import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeExterior

/-! Right logarithmic derivatives of holomorphic frames and ordered products of nine one-forms. -/

noncomputable section
set_option autoImplicit false

open Matrix Filter ExteriorAlgebra
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {z : V}

def m (g : Gauge z) : Mat V := g.diff * g.back

theorem m_degree (g : Gauge z) (i j : Fin 4) :
    m g i j ∈ ⋀[ℂ]^1 (V →L[ℂ] ℂ) := by
  rw [m,Matrix.mul_apply,exteriorPower,pow_one]
  refine Submodule.sum_mem _ fun k _ => ?_
  have h : g.diff i k ∈ LinearMap.range (ExteriorAlgebra.ι ℂ) := ⟨_,rfl⟩
  have e : g.back k j ∈ (1 : Submodule ℂ (Forms V)) := Submodule.mem_one.mpr ⟨_,rfl⟩
  simpa only [mul_one] using Submodule.mul_mem_mul h e

def prod9 (M : Fin 9 → Mat V) : Mat V :=
  M 0 * (M 1 * (M 2 * (M 3 * (M 4 * (M 5 * (M 6 * (M 7 * M 8)))))))

private theorem front_degree {n : ℕ} {A B : Mat V}
    (h : ∀ i j, A i j ∈ ⋀[ℂ]^1 (V →L[ℂ] ℂ))
    (k : ∀ i j, B i j ∈ ⋀[ℂ]^n (V →L[ℂ] ℂ)) (i j : Fin 4) :
    (A * B) i j ∈ ⋀[ℂ]^(n+1) (V →L[ℂ] ℂ) := by
  rw [Matrix.mul_apply,exteriorPower,pow_succ']
  refine Submodule.sum_mem _ fun l _ => Submodule.mul_mem_mul ?_ (k l j)
  simpa only [exteriorPower,pow_one] using h i l

variable (M : Fin 9 → Mat V) (h : ∀ k i j, M k i j ∈ ⋀[ℂ]^1 (V →L[ℂ] ℂ))

include h in
theorem prod9_degree (i j : Fin 4) : prod9 M i j ∈ ⋀[ℂ]^9 (V →L[ℂ] ℂ) :=
  front_degree (h 0) (front_degree (h 1) (front_degree (h 2) (front_degree (h 3)
    (front_degree (h 4) (front_degree (h 5) (front_degree (h 6)
      (front_degree (h 7) (h 8)))))))) i j

include h in
theorem trace_prod9_degree : (prod9 M).trace ∈ ⋀[ℂ]^9 (V →L[ℂ] ℂ) := by
  rw [Matrix.trace]
  exact Submodule.sum_mem _ fun i _ => prod9_degree M h i i

section Difference

variable (g f u : Gauge z) (he : ∀ᶠ t in 𝓝 z, g.frame t * f.frame t = u.frame t)

include he in
theorem edge_back : f.back = u.back * g.coeff := by
  have ht : (g * f).frame z = u.frame z := he.self_of_nhds
  have hu : u.back = f.back * g.back := by
    rw [← Gauge.back_mul,Gauge.back,Gauge.back,ht]
  rw [hu,mul_assoc,g.cancel',mul_one]

include he in
theorem edge_diff : m u - m g = g.coeff * f.diff * u.back := by
  have hd : u.diff = (g * f).diff := by
    ext i j
    have h₀ : (fun t => (u.frame t).val i j) =ᶠ[𝓝 z]
        (fun t => ((g * f).frame t).val i j) := by
      filter_upwards [he] with t ht
      rw [← ht]
      rfl
    simp only [Gauge.diff,Matrix.of_apply,h₀.fderiv_eq]
  have ht : (g * f).frame z = u.frame z := he.self_of_nhds
  have hu : u.back = f.back * g.back := by
    rw [← Gauge.back_mul,Gauge.back,Gauge.back,ht]
  rw [m,m,hd,Gauge.diff_mul,add_mul,mul_assoc g.diff,hu,← mul_assoc f.coeff,f.cancel,
    one_mul,add_sub_cancel_left]

end Difference

private theorem contract (g : Gauge z) (A : Mat V) :
    g.back * (g.coeff * A) = A := by rw [← mul_assoc,g.cancel',one_mul]

private theorem contract' (g : Gauge z) (A : Mat V) :
    g.coeff * (g.back * A) = A := by rw [← mul_assoc,g.cancel,one_mul]

private theorem cycle_coeff (g : Gauge z) (A : Mat V) :
    (A * g.coeff).trace = (g.coeff * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Gauge.coeff,
    RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => (Algebra.commutes _ _).symm

theorem cup_maurer (g : Fin 10 → Gauge z) (f : Fin 9 → Gauge z)
    (he : ∀ k, ∀ᶠ t in 𝓝 z, (g k.castSucc).frame t * (f k).frame t = (g k.succ).frame t) :
    cup [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8] =
      (prod9 fun k => m (g k.succ) - m (g k.castSucc)).trace := by
  have hb (k : Fin 9) := edge_back (g k.castSucc) (f k) (g k.succ) (he k)
  have hd (k : Fin 9) := edge_diff (g k.castSucc) (f k) (g k.succ) (he k)
  have hb₀ : undo [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8] =
      (g 9).back * (g 0).coeff := by
    simp only [undo,hb,one_mul,mul_assoc,
      show (0 : Fin 9).succ = 1 from rfl,show (0 : Fin 9).castSucc = 0 from rfl,
      show (1 : Fin 9).succ = 2 from rfl,show (1 : Fin 9).castSucc = 1 from rfl,
      show (2 : Fin 9).succ = 3 from rfl,show (2 : Fin 9).castSucc = 2 from rfl,
      show (3 : Fin 9).succ = 4 from rfl,show (3 : Fin 9).castSucc = 3 from rfl,
      show (4 : Fin 9).succ = 5 from rfl,show (4 : Fin 9).castSucc = 4 from rfl,
      show (5 : Fin 9).succ = 6 from rfl,show (5 : Fin 9).castSucc = 5 from rfl,
      show (6 : Fin 9).succ = 7 from rfl,show (6 : Fin 9).castSucc = 6 from rfl,
      show (7 : Fin 9).succ = 8 from rfl,show (7 : Fin 9).castSucc = 7 from rfl,
      show (8 : Fin 9).succ = 9 from rfl,show (8 : Fin 9).castSucc = 8 from rfl,contract']
  rw [cup,hb₀,← mul_assoc,cycle_coeff]
  simp only [prod9,hd]
  simp only [wedge,mul_one,mul_assoc,
    show (0 : Fin 9).succ = 1 from rfl,show (0 : Fin 9).castSucc = 0 from rfl,
    show (1 : Fin 9).succ = 2 from rfl,show (1 : Fin 9).castSucc = 1 from rfl,
    show (2 : Fin 9).succ = 3 from rfl,show (2 : Fin 9).castSucc = 2 from rfl,
    show (3 : Fin 9).succ = 4 from rfl,show (3 : Fin 9).castSucc = 3 from rfl,
    show (4 : Fin 9).succ = 5 from rfl,show (4 : Fin 9).castSucc = 4 from rfl,
    show (5 : Fin 9).succ = 6 from rfl,show (5 : Fin 9).castSucc = 5 from rfl,
    show (6 : Fin 9).succ = 7 from rfl,show (6 : Fin 9).castSucc = 6 from rfl,
    show (7 : Fin 9).succ = 8 from rfl,show (7 : Fin 9).castSucc = 7 from rfl,
    show (8 : Fin 9).succ = 9 from rfl,show (8 : Fin 9).castSucc = 8 from rfl,contract]

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
