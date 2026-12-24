import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeAmbientFibreAlgebraMap
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeAffineFibreUnramifiedCoordinates
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeLiftEtaleFibreEquation

/-! The actual smooth local ambient chart is cut out by a genuine lift of the original split node
equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra IsLocalRing

namespace WP.AlgebraicGeometry

/-- At a compatible actual local ambient immersion, flatness and the original split nodal fibre
chart give the original exact local defining equation. -/
theorem relativeNodeLocalAmbientEquation_from_originalFibre_of_finiteKernel
    {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [IsLocalRing A] [IsLocalRing B] [Module.Flat R B]
    [Algebra (MvPolynomial (Fin 2) R) A] [IsScalarTower R (MvPolynomial (Fin 2) R) A]
    [FormallyEtale (MvPolynomial (Fin 2) R) A]
    (φ : A →ₐ[R] B) (surj : Function.Surjective φ)
    (hFG : (RingHom.ker φ.toRingHom).FG)
    (m : Ideal R) (hm : m.map (algebraMap R A) ≤ maximalIdeal A) :
    let K := R ⧸ m
    let P := MvPolynomial (Fin 2) R
    let I := m.map (algebraMap R A)
    let J := m.map (algebraMap R B)
    let B₀ := B ⧸ J
    let N := RelativeNodeBinaryFibreRing K
    ∀ [Algebra N B₀] [IsScalarTower K N B₀] [FormallyEtale N B₀],
      (∀ i : Fin 2, Ideal.Quotient.mk J (φ (algebraMap P A (MvPolynomial.X i))) =
        algebraMap N B₀ (Ideal.Quotient.mk _ (MvPolynomial.X i))) →
      ∃ g ∈ RingHom.ker φ.toRingHom, RingHom.ker φ.toRingHom = Ideal.span {g} ∧
        g - algebraMap P A (MvPolynomial.X 0) * algebraMap P A (MvPolynomial.X 1) ∈ I := by
  intro K P I J B₀ N _ _ _ hCoord
  let A₀ := A ⧸ I
  let w : Fin 2 → A := fun i => algebraMap P A (MvPolynomial.X i)
  let x := Ideal.Quotient.mk I (w 0 * w 1)
  let N₀ : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1}
  let U : Ideal A₀ := Ideal.span {x}
  have hIJ : I.map φ.toRingHom = J := by
    change (m.map (algebraMap R A)).map φ.toRingHom = m.map (algebraMap R B)
    rw [Ideal.map_map]
    congr 1
    apply RingHom.ext
    exact φ.commutes
  have hIJle : I ≤ J.comap φ.toRingHom := Ideal.map_le_iff_le_comap.mp hIJ.le
  let φ₀R : A₀ →ₐ[R] B₀ := Ideal.quotientMapₐ J φ hIJle
  let φ₀ : A₀ →ₐ[K] B₀ := φ₀R.extendScalarsOfSurjective (R := R) (S := K)
    Ideal.Quotient.mk_surjective
  obtain ⟨f, hEt, hf⟩ := relativeNodeAmbientFibre_algHom (A := A) m
  let n : MvPolynomial (Fin 2) K →ₐ[K] N := Ideal.Quotient.mkₐ K N₀
  let b : N →ₐ[K] B₀ := IsScalarTower.toAlgHom K N B₀
  have hComm : φ₀.comp f = b.comp n := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hf]
    exact hCoord i
  let : Algebra (MvPolynomial (Fin 2) K) A₀ := f.toRingHom.toAlgebra
  let : FormallyEtale (MvPolynomial (Fin 2) K) A₀ := hEt
  have hU : N₀.map f.toRingHom = U := by
    change (Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1}).map f.toRingHom = _
    rw [Ideal.map_span, Set.image_singleton, map_mul]
    change Ideal.span {f (MvPolynomial.X 0) * f (MvPolynomial.X 1)} = _
    rw [hf, hf, ← map_mul]
  let U' := N₀.map f.toRingHom
  let Q' := A₀ ⧸ U'
  let Q := A₀ ⧸ U
  let e := Ideal.quotientEquivAlgOfEq K hU
  let j : N →ₐ[K] Q := e.toAlgHom.comp (Ideal.quotientMapₐ U' f Ideal.le_comap_map)
  let : Algebra N Q := j.toRingHom.toAlgebra
  let : Algebra N Q' := Ideal.Quotient.algebraQuotientMapQuotient (p := N₀)
  let : FormallyEtale N Q' := relativeNodeFormallyEtaleQuotientMap (A := A₀) N₀
  let eN : Q' ≃ₐ[N] Q := { __ := e.toRingEquiv, commutes' := fun _ => rfl }
  let : FormallyEtale N Q := FormallyEtale.of_equiv eN
  have hz : φ₀ x = 0 := by
    have hc := AlgHom.congr_fun hComm (MvPolynomial.X 0 * MvPolynomial.X 1)
    have hn : n (MvPolynomial.X 0 * MvPolynomial.X 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hn, map_zero, map_mul, hf, hf, ← map_mul] at hc
    exact hc
  have hKer : U ≤ RingHom.ker φ₀.toRingHom :=
    (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hz)
  let l : Q →ₐ[K] B₀ := Ideal.Quotient.liftₐ U φ₀ (fun _ ha => RingHom.mem_ker.mp (hKer ha))
  let lN : Q →ₐ[N] B₀ := {
    __ := l.toRingHom
    commutes' := fun y => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      change φ₀ (f p) = b (n p)
      exact AlgHom.congr_fun hComm p }
  let J' := I.map φ.toRingHom
  let B' := B ⧸ J'
  let eB := Ideal.quotientEquivAlgOfEq R hIJ.symm
  let : Algebra N B' := (eB.toRingHom.comp (algebraMap N B₀)).toAlgebra
  let eN : B₀ ≃ₐ[N] B' := { __ := eB.toRingEquiv, commutes' := fun _ => rfl }
  let : FormallyEtale N B' := FormallyEtale.of_equiv eN
  refine relativeNodeLiftOriginalFibreEquation_of_etaleFactor_of_finiteKernel (K := N) φ surj
    hFG m hm (w 0) (w 1)
    (eN.toAlgHom.comp lN) ?_
  apply RingHom.ext
  intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  rfl

/-- The same conclusion for the original Noetherian ambient. -/
theorem relativeNodeLocalAmbientEquation_from_originalFibre
    {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [Module.Flat R B]
    [Algebra (MvPolynomial (Fin 2) R) A] [IsScalarTower R (MvPolynomial (Fin 2) R) A]
    [FormallyEtale (MvPolynomial (Fin 2) R) A]
    (φ : A →ₐ[R] B) (surj : Function.Surjective φ)
    (m : Ideal R) (hm : m.map (algebraMap R A) ≤ maximalIdeal A) :
    let K := R ⧸ m
    let P := MvPolynomial (Fin 2) R
    let I := m.map (algebraMap R A)
    let J := m.map (algebraMap R B)
    let B₀ := B ⧸ J
    let N := RelativeNodeBinaryFibreRing K
    ∀ [Algebra N B₀] [IsScalarTower K N B₀] [FormallyEtale N B₀],
      (∀ i : Fin 2, Ideal.Quotient.mk J (φ (algebraMap P A (MvPolynomial.X i))) =
        algebraMap N B₀ (Ideal.Quotient.mk _ (MvPolynomial.X i))) →
      ∃ g ∈ RingHom.ker φ.toRingHom, RingHom.ker φ.toRingHom = Ideal.span {g} ∧
        g - algebraMap P A (MvPolynomial.X 0) * algebraMap P A (MvPolynomial.X 1) ∈ I :=
  relativeNodeLocalAmbientEquation_from_originalFibre_of_finiteKernel φ surj
    (IsNoetherian.noetherian _) m hm

end WP.AlgebraicGeometry
