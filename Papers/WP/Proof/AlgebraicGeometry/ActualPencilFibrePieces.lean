import Papers.WP.Proof.AlgebraicGeometry.ActualPencilShiftedHomogeneity

/-! Homogeneous components of the pencil algebra at any parameter value. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {R S : Type} [CommRing R] [CommRing S]

namespace Table

local notation "P" => MvPolynomial Bool R

variable [Fintype ι] [DecidableEq ι] {o : ι} [Algebra ℂ R] (p : Coord d o →ₐ[ℂ] R)

local notation "π" => Carrier.coordinates (universal_good d o) (MvPolynomial.map p.toRingHom)

instance instFibreAlgebra : Algebra R (Fibre p) :=
  Algebra.compHom (Fibre p) (C : R →+* P)

theorem coord_smul (r : R) (x : Fibre p) (i : ι) :
    π (r • x) i = C r * π x i := by
  change π ((C r : P) • x) i = _
  rw [map_smul, Pi.smul_apply, smul_eq_mul]

def grade (n : ℕ) : Submodule R (Fibre p) where
  carrier := {x | ∀ i, Shift (d i) n (π x i)}
  zero_mem' := fun i => by rw [map_zero, Pi.zero_apply]; exact Shift.zero _ _
  add_mem' := fun {x y} hx hy i => by
    rw [map_add, Pi.add_apply]
    exact (hx i).add (hy i)
  smul_mem' := fun r _ hx i => by rw [coord_smul]; exact (hx i).coeff _

theorem grade_iff {n : ℕ} {x : Fibre p} :
    x ∈ grade p n ↔ ∀ i, Shift (d i) n (π x i) := Iff.rfl

theorem grade_one (ho : d o = 0) : 1 ∈ grade p 0 := by
  rw [grade_iff, Carrier.coord_one]
  intro i
  dsimp only
  split
  · next hi =>
      subst i
      rw [ho]
      exact ⟨isHomogeneous_one _ _, by omega⟩
  · exact Shift.zero _ _

theorem grade_mul {m n : ℕ} {x y : Fibre p} (hx : x ∈ grade p m) (hy : y ∈ grade p n) :
    x * y ∈ grade p (m + n) := by
  rw [grade_iff, Carrier.coord_mul]
  intro k
  refine Shift.sum _ fun i => Shift.sum _ fun j => ?_
  rw [entry_map]
  exact ((grade_iff p).mp hx i).triple ((grade_iff p).mp hy j)
    (entry_shift (d := d) _ i j k)

end Table

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
