import Papers.WP.Proof.AlgebraicGeometry.RelativeNodalQuadraticEtaleRoot
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeFactoredCoordinateBasis
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeOriginalAffineEquation

/-! The actual étale factorization of the smooth ambient quadratic produces the original algebraic nodal chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra AlgebraicGeometry CategoryTheory KaehlerDifferential Module TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry

/-- On a genuine smooth ambient chart carrying a split quadratic, the chosen unit root gives an actual étale extension, an original point, the exact factorization, and full residue differential coordinates. -/
theorem relativeNodeEtaleFactor_hasCoordinates
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (q : Ideal A) [q.IsPrime] (b : Basis (Fin 2) A Ω[A⁄R])
    (u v α β γ g : A) (h : R) (hu : u ∈ q) (hv : v ∈ q) (hα : α ∈ q) (hβ : β ∉ q) (hγ : γ ∈ q)
    (hBu : b 0 = KaehlerDifferential.D R A u) (hBv : b 1 = KaehlerDifferential.D R A v)
    (hg : g = α * u ^ 2 + β * u * v + γ * v ^ 2 - algebraMap R A h) :
    ∃ (E : Type) (_ : CommRing E) (_ : Algebra R E) (j : A →ₐ[R] E)
      (p : PrimeSpectrum E) (coord : Fin 2 → E),
      j.toRingHom.Etale ∧ p.asIdeal.comap j.toRingHom = q ∧
      j g = coord 0 * coord 1 - algebraMap R E h ∧
      Nonempty (Basis (Fin 2) E Ω[E⁄R]) ∧
      Submodule.span p.asIdeal.ResidueField
        (Set.range fun i => (1 : p.asIdeal.ResidueField) ⊗ₜ[E] KaehlerDifferential.D R E (coord i)) = ⊤ := by
  obtain ⟨t, e, hEt, hRoot, _⟩ := nodalQuadraticEtale_unitRoot α β γ q hα hβ hγ
  let E := Localization.Away (nodalQuadraticEtalePair α β γ).X
  let : Algebra R E := ((algebraMap A E).comp (algebraMap R A)).toAlgebra
  let : IsScalarTower R A E := IsScalarTower.of_algebraMap_eq' rfl
  let : Etale A E := hEt
  let j : A →ₐ[R] E := IsScalarTower.toAlgHom R A E
  let p : Ideal E := RingHom.ker e.toRingHom
  let : p.IsPrime := RingHom.ker_isPrime e.toRingHom
  have hp : p.comap j.toRingHom = q := by
    ext x
    change e (algebraMap A E x) = 0 ↔ x ∈ q
    rw [e.commutes, ← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
  let uE := j u
  let vE := j v
  let αE := j α
  let γE := j γ
  let U := uE + (↑t⁻¹ : E) * γE * vE
  let V := αE * uE + (t : E) * vE
  let coord : Fin 2 → E := Fin.cases U (fun _ => V)
  let B := (b.baseChange E).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A E)
  have hB (i : Fin 2) (x : A) (hx : b i = KaehlerDifferential.D R A x) :
      B i = KaehlerDifferential.D R E (j x) := by
    let e' := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A E
    change e' ((b.baseChange E) i) = _
    rw [Basis.baseChange_apply, hx]
    apply e'.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap R A E x).symm
  have hEq : j g = U * V - algebraMap R E h := by
    rw [hg]
    simp only [map_sub, map_add, map_mul, map_pow, j.commutes]
    exact congrArg (fun x => x - algebraMap R E h)
      (nodalQuadratic_factor_of_unit_root (j α) (j β) (j γ) uE vE t hRoot).symm
  have hq (x : A) (hx : x ∈ q) : j x ∈ p := by
    change x ∈ p.comap j.toRingHom
    rwa [hp]
  refine ⟨E, inferInstance, inferInstance, j, ⟨p, inferInstance⟩, coord,
    RingHom.etale_algebraMap.mpr hEt, hp, hEq, ⟨B⟩, ?_⟩
  exact relativeNodeFactoredCoordinateBasis_residue p B uE vE αE γE
    (hq u hu) (hq v hv) (hq α hα) (hq γ hγ) t (hB 0 u hBu) (hB 1 v hBv)

end WP.AlgebraicGeometry
