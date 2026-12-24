import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeEtaleCriticalNeighbourhood
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeCriticalCentreJet
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeEtaleCoordinateDerivations

/-! The actual critical base contains its original pointed diagonal and exact translated split equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra KaehlerDifferential Module TensorProduct

namespace WP.AlgebraicGeometry

/-- The chosen critical-base chart has the actual original point and a genuine translated split jet whose first derivatives vanish on the diagonal. -/
theorem relativeNodeOriginalCriticalBase
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Smooth R A]
    (m : Ideal R) (q : Ideal A) [q.IsPrime] (hm : m.map (algebraMap R A) ≤ q)
    (b : Basis (Fin 2) A Ω[A⁄R]) (w : Fin 2 → A) (hw : ∀ i, b i = KaehlerDifferential.D R A (w i))
    (hW0 : w 0 ∈ q) (hW1 : w 1 ∈ q) (g : A) (hg : g ∈ q)
    (hFibre : g - w 0 * w 1 ∈ m.map (algebraMap R A)) :
    ∃ d ∉ q, let T := Localization.Away d
      let f := fun i => algebraMap A T (relativeNodeCoordinateDerivation b i g)
      let I : Ideal T := Ideal.span (Set.range f)
      let C := T ⧸ I
      let a : T →ₐ[R] C := Ideal.Quotient.mkₐ R I
      let S := C ⊗[R] T
      let base : C →+* S := Algebra.TensorProduct.includeLeftRingHom
      let p : S →ₐ[C] C := relativeNodeAmbientDiagonal a
      let wT := fun i => algebraMap A T (w i)
      let wS : Fin 2 → S := fun i => relativeNodeAmbientTranslatedCoordinate a (wT i)
      let B := relativeNodeAmbientDiagonalBasis (C := C) (relativeNodeBaseChangedCoordinateBasis (T := T) b)
      let gT := algebraMap A T g
      let gS : S := 1 ⊗ₜ[R] gT
      Etale R C ∧ ∃ s : PrimeSpectrum C,
        s.asIdeal.comap (a.toRingHom.comp (algebraMap A T)) = q ∧
        p gS ∈ s.asIdeal ∧
        (∀ i, p (wS i) = 0) ∧
        (∀ i, B i = KaehlerDifferential.D C S (wS i)) ∧
        (∀ i, p (relativeNodeCoordinateDerivation B i gS) = 0) ∧
        gS - base (p gS) - wS 0 * wS 1 ∈ s.asIdeal.map base := by
  obtain ⟨d, hd, hEt, s, hs⟩ :=
    relativeNodeEtaleCriticalNeighbourhood_of_splitJet m q hm b w hw hW0 hW1 g (Submodule.mem_sup_left hFibre)
  let T := Localization.Away d
  let f := fun i => algebraMap A T (relativeNodeCoordinateDerivation b i g)
  let I : Ideal T := Ideal.span (Set.range f)
  let C := T ⧸ I
  let a : T →ₐ[R] C := Ideal.Quotient.mkₐ R I
  let S := C ⊗[R] T
  let p := relativeNodeAmbientDiagonal a
  let wT := fun i => algebraMap A T (w i)
  let wS := fun i => relativeNodeAmbientTranslatedCoordinate a (wT i)
  let bT := relativeNodeBaseChangedCoordinateBasis (T := T) b
  let B := relativeNodeAmbientDiagonalBasis (C := C) bT
  let gT := algebraMap A T g
  let gS : S := 1 ⊗ₜ[R] gT
  have hpt : s.asIdeal.comap (a.toRingHom.comp (algebraMap A T)) = q := hs
  have hptMem (x : A) (hx : x ∈ q) : a (algebraMap A T x) ∈ s.asIdeal := by
    change x ∈ s.asIdeal.comap (a.toRingHom.comp (algebraMap A T))
    exact hpt.symm ▸ hx
  have hpG : p gS ∈ s.asIdeal := by
    change relativeNodeAmbientDiagonal a (1 ⊗ₜ[R] gT) ∈ s.asIdeal
    rw [relativeNodeAmbientDiagonal_tmul, one_mul]
    exact hptMem g hg
  have hbT (i : Fin 2) : bT i = KaehlerDifferential.D R T (wT i) :=
    relativeNodeBaseChangedCoordinateBasis_apply b i (w i) (hw i)
  refine ⟨d, hd, hEt, s, hpt, hpG, (fun i => relativeNodeAmbientDiagonal_translated a (wT i)),
    relativeNodeAmbientDiagonalBasis_apply a bT wT hbT, ?_, ?_⟩
  · intro i
    change p (relativeNodeCoordinateDerivation B i gS) = 0
    rw [relativeNodeAmbientDiagonalDerivative_tmul, relativeNodeAmbientDiagonal_tmul, one_mul]
    change a (relativeNodeCoordinateDerivation bT i (algebraMap A T g)) = 0
    rw [relativeNodeBaseChangedCoordinateDerivation_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  · have hmT : m.map (algebraMap R T) ≤ s.asIdeal.comap a.toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      change a (algebraMap R T r) ∈ s.asIdeal
      rw [IsScalarTower.algebraMap_apply R A T]
      exact hptMem (algebraMap R A r) (hm (Ideal.mem_map_of_mem _ hr))
    have hFibreT : gT - wT 0 * wT 1 ∈ m.map (algebraMap R T) := by
      have h := Ideal.mem_map_of_mem (algebraMap A T) hFibre
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R A T] at h
      change algebraMap A T g - algebraMap A T (w 0) * algebraMap A T (w 1) ∈ _
      rw [← map_mul, ← map_sub]
      exact h
    exact relativeNodeCriticalCentreJet a s.asIdeal m hmT (wT 0) (wT 1) gT
      (hptMem (w 0) hW0) (hptMem (w 1) hW1) (hptMem g hg) hFibreT

end WP.AlgebraicGeometry
