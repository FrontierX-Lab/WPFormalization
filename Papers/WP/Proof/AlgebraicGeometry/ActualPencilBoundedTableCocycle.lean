import Papers.WP.Proof.AlgebraicGeometry.ActualPencilTableCocycle

/-! The bounded cocycles are precisely the linearized table coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

open PencilGrad PencilGrad.Table

variable {R K ι : Type} [CommRing R] [Field K] [Fintype ι] [DecidableEq ι]
    {w : ι → ℕ} {o : ι}

variable {B : Type} [CommRing B] [Algebra K[X] B] [Algebra K B]
    [IsScalarTower K K[X] B] (b : Basis ι K[X] B)

def readCoeffs (w : ι → ℕ) : bounded w b →ₗ[K] Table w K where
  toFun u p := (b.repr (u.val.val (b p.1.1) (b p.1.2)) p.2.val.1).coeff p.2.val.2
  map_add' := by
    intro u v
    funext p
    change (b.repr (u.val.val _ _ + v.val.val _ _) _).coeff _ = _
    rw [map_add, Finsupp.add_apply, coeff_add]
    rfl
  map_smul' := by
    intro a u
    funext p
    change ((b.repr.restrictScalars K) (a • u.val.val _ _) _).coeff _ = _
    rw [map_smul, Finsupp.smul_apply, coeff_smul]
    rfl

theorem readCoeffs_terms (u : bounded w b) (i j k : ι) :
    b.repr (u.val.val (b i) (b j)) k = terms (readCoeffs b w u) i j k := by
  refine (terms_unique _ _ _ _ ((bounded_mem _).mp u.property i j k) ?_).symm
  rintro z rfl
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem readCoeffs_injective [Finite ι] (w : ι → ℕ) : Function.Injective (readCoeffs b w) := by
  classical
  let _ := Fintype.ofFinite ι
  intro u v h
  apply read_injective
  apply Subtype.ext
  funext a
  exact (readCoeffs_terms b u _ _ _).trans (by rw [h, ← readCoeffs_terms]; rfl)

private def build (z : Table w K) : B →ₗ[K[X]] B →ₗ[K[X]] B :=
  b.constr K[X] fun i => b.constr K[X] fun j => b.equivFun.symm (terms z i j)

omit [Algebra K B] [IsScalarTower K K[X] B] in
private theorem build_apply (z : Table w K) (i j k : ι) :
    b.repr (build b z (b i) (b j)) k = terms z i j k := by
  rw [build, Basis.constr_basis, Basis.constr_basis]
  exact congrFun (b.equivFun.apply_symm_apply _) k

theorem readCoeffs_range {c : Table w K} (ho : b o = 1)
    (hb : ∀ i j k, b.repr (b i * b j) k = terms c i j k) (z : Table w K) :
    z ∈ (readCoeffs b w).range ↔ Linearized o c z := by
  constructor
  · rintro ⟨u, rfl⟩
    exact (cycle_iff b u.val.val ho hb (readCoeffs_terms b u)).mp u.val.property
  intro hz
  let v : cycles K[X] B := ⟨build b z, (cycle_iff b _ ho hb (build_apply b z)).mpr hz⟩
  have hv : v ∈ bounded w b := by
    rw [bounded_mem]
    intro i j k
    change Bound _ _ (b.repr (build b z _ _) _)
    rw [build_apply]
    exact terms_bound _ _ _ _
  refine ⟨⟨v, hv⟩, ?_⟩
  funext p
  rcases p with ⟨⟨i, j⟩, t⟩
  change (b.repr (build b z (b i) (b j)) t.val.1).coeff t.val.2 = _
  rw [build_apply, terms_coeff]

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
