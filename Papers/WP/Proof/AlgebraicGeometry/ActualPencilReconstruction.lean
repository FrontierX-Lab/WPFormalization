import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFramePoint
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFreeAlgebra

/-! Evaluation recovers the original ring from its structure constants. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {o : ι} {K : Type} [Field K]
    {A : Type} [CommRing A] [Algebra K A] {G : ℕ → Submodule K A}
    {s t : A}
namespace Frame

variable (B : Frame K G s t d o)


open Table
variable [GradedAlgebra G] [Fintype ι] [DecidableEq ι]

local notation "P" => MvPolynomial Bool K
local notation "E" => (evalPair (K := K) s t)
local notation "D" => Carrier B.good (RingHom.id P)
local notation "π" => Carrier.coordinates B.good (RingHom.id P)

private theorem eval_mult (x y : ι → P) :
    (∑ k, E (mult (RingHom.id P) B.table x y k) * B.v k) =
      (∑ i, E (x i) * B.v i) * ∑ j, E (y j) * B.v j := by
  simp only [mult, RingHom.id_apply, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, B.products]
  ac_rfl

def recover : D →+* A where
  toFun x := ∑ i, E (π x i) * B.v i
  map_zero' := by simp
  map_one' := by
    change ∑ i, E (if i = o then 1 else 0) * B.v i = 1
    rw [Finset.sum_eq_single o]
    · simp [B.unit]
    · exact fun i _ hi => by simp [hi]
    · simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_mul' x y := B.eval_mult (π x) (π y)

theorem recover_apply (x : D) :
    B.recover x = ∑ i, E (π x i) * B.v i := rfl

theorem recover_single (i : ι) (p : P) :
    B.recover ((π).symm (fun j => if j = i then p else 0)) = E p * B.v i := by
  rw [B.recover_apply, LinearEquiv.apply_symm_apply, Finset.sum_eq_single i]
  · simp
  · exact fun j _ hj => by simp [hj]
  · simp

theorem recover_injective : Function.Injective B.recover := by
  intro x y h
  exact (π).injective (funext (B.detects (π x) (π y) h))

theorem recover_surjective : Function.Surjective B.recover := by
  intro a
  induction a using DirectSum.Decomposition.inductionOn G with
  | zero => exact ⟨0, map_zero _⟩
  | @homogeneous n x =>
    let r := (B.basis n).repr x
    let p (z : Monomial d n) : P :=
      C (r z) * X false ^ z.val.2 * X true ^ (n - (d z.val.1 + z.val.2))
    refine ⟨∑ z, (π).symm (fun j => if j = z.val.1 then p z else 0), ?_⟩
    have h := congrArg (G n).subtype ((B.basis n).sum_repr x)
    rw [map_sum] at h
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) h
    rw [B.recover_single, map_smul, Submodule.subtype_apply, B.apply, Algebra.smul_def]
    simp only [p, evalPair, map_mul, map_pow, aeval_C, aeval_X, Bool.false_eq_true, ↓reduceIte]
    dsimp only [r]
    ac_rfl
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, map_add _ _ _⟩

def ringEquiv : D ≃+* A :=
  RingEquiv.ofBijective B.recover ⟨B.recover_injective, B.recover_surjective⟩

end Frame

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
