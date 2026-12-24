import Papers.WP.Proof.AlgebraicGeometry.ActualPencilUniversalFibre

/-! Intrinsic homogeneous pieces in the parameter algebra, also over rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {R S : Type} [CommRing R] [CommRing S]

namespace Table

variable [Fintype ι] [DecidableEq ι] {o : ι} [Algebra ℂ R]

def homogeneousTerm (p : Coord d o →ₐ[ℂ] R) {n : ℕ} (z : Monomial d n) (x : R) :
    Fibre p :=
  (Carrier.coordinates (universal_good d o) (MvPolynomial.map p.toRingHom)).symm
    (fun j => if j = z.val.1 then
      C x * X false ^ z.val.2 * X true ^ (n - (d z.val.1 + z.val.2)) else 0)

def Piece (p : Coord d o →ₐ[ℂ] R) (n : ℕ) (x : Fibre p) : Prop :=
  ∃ r : Monomial d n → R, x = ∑ z, homogeneousTerm p z (r z)

end Table

variable {o : ι} {K : Type} [Field K]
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

variable [Algebra ℂ K]

theorem fibreEquiv_term {n : ℕ} (z : Monomial d n) (x : K) :
    B.fibreEquiv (homogeneousTerm B.point z x) = x • (B.basis n z).val := by
  let w : P := C x * X false ^ z.val.2 * X true ^ (n - (d z.val.1 + z.val.2))
  have h : B.atPoint (homogeneousTerm B.point z x) =
      (π).symm (fun j => if j = z.val.1 then w else 0) := rfl
  change B.recover (B.atPoint _) = _
  rw [h, B.recover_single, B.apply, Algebra.smul_def]
  simp only [evalPair, w, map_mul, map_pow, aeval_C, aeval_X, Bool.false_eq_true, ↓reduceIte]
  ac_rfl

theorem fibreEquiv_homogeneous (n : ℕ) (x : Fibre B.point) :
    B.fibreEquiv x ∈ G n ↔ Piece B.point n x := by
  constructor
  · intro h
    let y : G n := ⟨B.fibreEquiv x,h⟩
    refine ⟨(B.basis n).repr y, B.fibreEquiv.injective ?_⟩
    have hsum := congrArg (G n).subtype ((B.basis n).sum_repr y)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at hsum
    rw [map_sum]
    simp only [B.fibreEquiv_term]
    exact hsum.symm
  · rintro ⟨r, rfl⟩
    rw [map_sum]
    refine Submodule.sum_mem _ fun z _ => ?_
    rw [B.fibreEquiv_term]
    exact (G n).smul_mem _ (B.basis n z).property

end Frame

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
