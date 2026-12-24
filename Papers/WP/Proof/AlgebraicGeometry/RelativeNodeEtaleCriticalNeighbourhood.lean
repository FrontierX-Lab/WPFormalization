import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeCriticalDerivatives
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeEtaleCriticalBase
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeBasisOnPrincipalOpen
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The true critical locus of a locally split nodal equation is étale in a principal neighborhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra KaehlerDifferential Module TensorProduct

namespace WP.AlgebraicGeometry

/-- The coordinate Hessian of a split node identifies the two critical differentials as a basis over its actual residue field. -/
theorem relativeNodeCriticalDerivatives_span_residue {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (m : Ideal R) (q : Ideal A) [q.IsPrime] (hm : m.map (algebraMap R A) ≤ q)
    (b : Basis (Fin 2) A Ω[A⁄R]) (w : Fin 2 → A) (hw : ∀ i, b i = KaehlerDifferential.D R A (w i))
    (hw0 : w 0 ∈ q) (hw1 : w 1 ∈ q)
    (g : A) (hg : g - w 0 * w 1 ∈ m.map (algebraMap R A) ⊔ q ^ 3) :
    Submodule.span q.ResidueField
      (Set.range fun i => (1 : q.ResidueField) ⊗ₜ[A]
        KaehlerDifferential.D R A (relativeNodeCoordinateDerivation b i g)) = ⊤ := by
  let K := q.ResidueField
  let p : A →ₐ[R] K := IsScalarTower.toAlgHom R A K
  let D := relativeNodeCoordinateDerivation b
  have hker : RingHom.ker p.toRingHom = q := Ideal.ker_algebraMap_residueField q
  have hm' : m.map (algebraMap R A) ≤ RingHom.ker p.toRingHom := by rwa [hker]
  have hg' : g - w 0 * w 1 ∈ m.map (algebraMap R A) ⊔ (RingHom.ker p.toRingHom) ^ 3 := by rwa [hker]
  have hp0 : p (w 0) = 0 := RingHom.mem_ker.mp (hker.symm ▸ hw0)
  have hp1 : p (w 1) = 0 := RingHom.mem_ker.mp (hker.symm ▸ hw1)
  have hD (i j : Fin 2) :
      p (D i (D j g)) = if i = j then 0 else 1 := by
    rw [relativeNodeSplitJet_secondDerivative p m hm' (D i) (D j) g (w 0) (w 1) hp0 hp1 hg']
    change p (relativeNodeCoordinateDerivation b i (w 0)) *
        p (relativeNodeCoordinateDerivation b j (w 1)) +
      p (relativeNodeCoordinateDerivation b i (w 1)) *
        p (relativeNodeCoordinateDerivation b j (w 0)) = _
    simp only [relativeNodeCoordinateDerivation_apply_coordinate b w hw]
    fin_cases i <;> fin_cases j <;> simp
  let v : Fin 2 → Ω[A⁄R] := fun i => KaehlerDifferential.D R A (D i g)
  let bv := b.baseChange K
  have hEval (i j : Fin 2) : bv.repr ((1 : K) ⊗ₜ[A] v j) i = if i = j then 0 else 1 := by
    change (b.baseChange K).repr ((1 : K) ⊗ₜ[A] v j) i = _
    rw [Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
    exact hD i j
  have hv0 : (1 : K) ⊗ₜ[A] v 0 = bv 1 := by
    apply bv.repr.injective
    ext j
    rw [hEval, Basis.repr_self, Finsupp.single_apply]
    fin_cases j <;> simp
  have hv1 : (1 : K) ⊗ₜ[A] v 1 = bv 0 := by
    apply bv.repr.injective
    ext j
    rw [hEval, Basis.repr_self, Finsupp.single_apply]
    fin_cases j <;> simp
  have hrange : Set.range (fun i => (1 : K) ⊗ₜ[A] v i) = Set.range bv := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨1, hv0.symm⟩
      · exact ⟨0, hv1.symm⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨1, hv1⟩
      · exact ⟨0, hv0⟩
  exact hrange.symm ▸ bv.span_eq

/-- The actual critical zero locus of the original equation becomes étale over the original base near its split nodal point. -/
theorem relativeNodeEtaleCriticalNeighbourhood_of_splitJet
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Smooth R A]
    (m : Ideal R) (q : Ideal A) [q.IsPrime] (hm : m.map (algebraMap R A) ≤ q)
    (b : Basis (Fin 2) A Ω[A⁄R]) (w : Fin 2 → A) (hw : ∀ i, b i = KaehlerDifferential.D R A (w i))
    (hw0 : w 0 ∈ q) (hw1 : w 1 ∈ q) (g : A)
    (hg : g - w 0 * w 1 ∈ m.map (algebraMap R A) ⊔ q ^ 3) :
    ∃ d ∉ q, let T := Localization.Away d
      let coord := fun i => algebraMap A T (relativeNodeCoordinateDerivation b i g)
      let C := T ⧸ Ideal.span (Set.range coord)
      Etale R C ∧ ∃ t : PrimeSpectrum C, t.asIdeal.comap
        ((Ideal.Quotient.mk (Ideal.span (Set.range coord))).comp (algebraMap A T)) = q := by
  let f := fun i => relativeNodeCoordinateDerivation b i g
  let v := fun i => KaehlerDifferential.D R A (f i)
  have hSpan := relativeNodeCriticalDerivatives_span_residue m q hm b w hw hw0 hw1 g hg
  obtain ⟨d, hd, basis, hBasis⟩ := relativeNodeBasis_away_of_spans_residue b v q hSpan
  let T := Localization.Away d
  let : Smooth R T := Smooth.comp R A T
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A T
  let coord := fun i => algebraMap A T (f i)
  have hCoords (i : Fin 2) : basis.map e i = KaehlerDifferential.D R T (coord i) := by
    rw [Module.Basis.map_apply, hBasis]
    apply e.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap R A T (f i)).symm
  let I : Ideal T := Ideal.span (Set.range coord)
  refine ⟨d, hd, relativeNodeEtaleZeroSection_of_basis coord (basis.map e) hCoords, ?_⟩
  have hQ : (⟨q, inferInstance⟩ : PrimeSpectrum A) ∈ Set.range (PrimeSpectrum.comap (algebraMap A T)) := by
    rw [PrimeSpectrum.localization_away_comap_range T d]
    exact hd
  obtain ⟨t, ht⟩ := hQ
  have hT : t.asIdeal.comap (algebraMap A T) = q := congrArg PrimeSpectrum.asIdeal ht
  have hker : RingHom.ker (algebraMap A q.ResidueField) = q := Ideal.ker_algebraMap_residueField q
  let p : A →ₐ[R] q.ResidueField := IsScalarTower.toAlgHom R A q.ResidueField
  have hI : I ≤ t.asIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change f i ∈ t.asIdeal.comap (algebraMap A T)
    rw [hT, ← hker]
    exact relativeNodeSplitJet_firstDerivative p m (hker.symm ▸ hm)
      (relativeNodeCoordinateDerivation b i) g (w 0) (w 1)
      (RingHom.mem_ker.mp (hker.symm ▸ hw0)) (RingHom.mem_ker.mp (hker.symm ▸ hw1))
      (hker.symm ▸ hg)
  let z : Ideal (T ⧸ I) := t.asIdeal.map (Ideal.Quotient.mk I)
  have hz : z.IsPrime := Ideal.map_isPrime_of_surjective (f := Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hI)
  refine ⟨⟨z, hz⟩, ?_⟩
  rw [← Ideal.comap_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
  change (t.asIdeal ⊔ RingHom.ker (Ideal.Quotient.mk I)).comap (algebraMap A T) = q
  rw [Ideal.mk_ker, sup_eq_left.mpr hI, hT]

end WP.AlgebraicGeometry
