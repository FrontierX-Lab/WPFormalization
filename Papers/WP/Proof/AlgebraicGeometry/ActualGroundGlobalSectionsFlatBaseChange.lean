import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleOrderedCech
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleAffineBaseChange

/-! The actual global sections of an original quasi-coherent module commute
with flat affine scalar extension through the genuine finite Čech equalizer. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TensorProduct
open WP.AlgebraicGeometry.AffineH1
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
  (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))
  (M : X.Modules) (N : Y.Modules)
  (e : (Scheme.Modules.pullback g).obj M ⟶ N)

private abbrev F := (affineGroundModuleSheafFunctor q).obj M
private abbrev G := (affineGroundModuleSheafFunctor p).obj N

variable {m : ℕ} (U : Fin m → X.Opens)
private abbrev V (i : Fin m) := g ⁻¹ᵁ U i
private abbrev C := actualFiniteOrderedCechComplex (F (q := q) M) U
private abbrev D := actualFiniteOrderedCechComplex (G (p := p) N) (V (g := g) U)

set_option maxHeartbeats 900000 in
-- The original global-section comparison is matched to the same degree-zero cochains.
private theorem top_tensor_comm (z : K ⊗[R] (F (q := q) M).obj.obj (op ⊤)) :
    actualGroundPullbackOrderedCechTensor q p g H.w M N e U 0
        (AlgebraTensorModule.lTensor K K (actualFiniteOrderedCech_topCochain (F (q := q) M) U) z) =
      actualFiniteOrderedCech_topCochain (G (p := p) N) (V (g := g) U)
        (actualGroundPullbackSectionTensor q p g H.w M N e ⊤ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    let α := actualFiniteOrderedCech_topCochain (F (q := q) M) U
    let u := actualGroundPullbackOrderedCechTensor q p g H.w M N e U 0
    let β := actualFiniteOrderedCech_topCochain (G (p := p) N) (V (g := g) U)
    rw [AlgebraTensorModule.lTensor_tmul, actualGroundPullbackSectionTensor_tmul, map_smul]
    have h : b ⊗ₜ[R] α x = b • ((1 : K) ⊗ₜ[R] α x) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    change u (b ⊗ₜ[R] α x) = b • β (actualGroundPullbackSection q p g H.w M N e ⊤ x)
    rw [h, map_smul]
    exact congrArg (b • ·) (actualGroundPullbackOrderedCechTensor_topCochain q p g H.w M N e U x)
  | add x y hx hy => simp only [map_add, hx, hy]

variable [M.IsQuasicoherent] [IsIso e]

set_option maxHeartbeats 1400000 in
-- The two actual Čech terms and the affine tensor proofs retain the original scheme maps.
/-- The canonical global-section tensor map is bijective for a flat affine
scalar extension, using a genuine finite affine open cover of the original
separated scheme. -/
theorem actualGroundPullbackTopSectionsTensor_bijective_of_flat_affineCover
    [Module.Flat R K] [X.IsSeparated] (hU : iSup U = ⊤) (hAff : ∀ i, IsAffineOpen (U i)) :
    Function.Bijective (actualGroundPullbackSectionTensor q p g H.w M N e ⊤) := by
  let V₀ := V (g := g) U
  have hV : iSup V₀ = ⊤ := g.iSup_preimage_eq_top hU
  let C₀ := C (q := q) M U
  let D₀ := D (p := p) (g := g) N U
  let α := actualFiniteOrderedCech_topCochain (F (q := q) M) U
  let d := (C₀.d 0 1).hom
  let β := actualFiniteOrderedCech_topCochain (G (p := p) N) V₀
  let u (j : ℕ) := actualGroundPullbackOrderedCechTensor q p g H.w M N e U j
  let τ := actualGroundPullbackSectionTensor q p g H.w M N e ⊤
  have hA : Function.Injective α :=
    actualFiniteOrderedCech_topCochain_injective (F (q := q) M) U hU
  have hB : Function.Injective β :=
    actualFiniteOrderedCech_topCochain_injective (G (p := p) N) V₀ hV
  have hBij (j : ℕ) : Function.Bijective (u j) := by
    apply actualGroundPullbackOrderedCechTensor_bijective
    intro s
    apply actualGroundPullbackSectionTensor_bijective_of_affine H M N e
    exact IsAffineOpen.iInf (fun i => hAff (s.val i))
  refine ⟨?_,?_⟩
  · intro w z hwz
    apply Module.Flat.lTensor_preserves_injective_linearMap α hA
    apply (hBij 0).injective
    exact (top_tensor_comm H M N e U w).trans
      ((congrArg β hwz).trans (top_tensor_comm H M N e U z).symm)
  · have hx : Function.Exact α d := by
      intro x
      constructor
      · intro hx
        obtain ⟨s,hs⟩ := exists_topSection_of_actualOrderedCechCycle (F (q := q) M) U hU x hx
        exact ⟨s,funext hs⟩
      · rintro ⟨s,rfl⟩
        exact actualFiniteOrderedCech_topCochain_cycle (F (q := q) M) U s
    have hFlatExact := Module.Flat.lTensor_exact K hx
    intro y
    obtain ⟨z,hz⟩ := (hBij 0).surjective (β y)
    have hdz : d.lTensor K z = 0 := by
      apply (hBij 1).injective
      have he := actualGroundPullbackOrderedCechTensor_differential q p g H.w M N e U 0 z
      change u 1 (d.lTensor K z) = D₀.d 0 1 (u 0 z) at he
      rw [map_zero, he, hz]
      exact actualFiniteOrderedCech_topCochain_cycle (G (p := p) N) V₀ y
    obtain ⟨w,hw⟩ := (hFlatExact z).mp hdz
    refine ⟨w,hB ?_⟩
    change β (τ w) = β y
    have ht := (top_tensor_comm H M N e U w).symm
    change β (τ w) = u 0 (α.lTensor K w) at ht
    exact ht.trans ((congrArg (u 0) hw).trans hz)

/-- The actual global section comparison is bijective under flat affine
scalar extension on the original quasi-compact separated family. -/
theorem actualGroundPullbackTopSectionsTensor_bijective_of_flat
    [Module.Flat R K] [QuasiCompact q] [IsSeparated q] :
    Function.Bijective (actualGroundPullbackSectionTensor q p g H.w M N e ⊤) := by
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace q
  let : X.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  let A := X.affineCover.finiteSubcover
  let j := (Fintype.equivFin A.I₀).symm
  let U₀ (i : Fin (Fintype.card A.I₀)) := (A.f (j i)).opensRange
  have hAff (i : Fin (Fintype.card A.I₀)) : IsAffineOpen (U₀ i) := by
    let : IsAffine (A.X (j i)) := by dsimp [A]; infer_instance
    exact isAffineOpen_opensRange (A.f (j i))
  have hCov : iSup U₀ = ⊤ :=
    (j.surjective.iSup_comp (fun i => (A.f i).opensRange)).trans A.iSup_opensRange
  exact actualGroundPullbackTopSectionsTensor_bijective_of_flat_affineCover H M N e U₀ hCov hAff

/-- The flat global-sections isomorphism uses the original canonical
section pullback for its forward linear map. -/
def actualGroundPullbackTopSectionsTensorEquiv_of_flat
    [Module.Flat R K] [QuasiCompact q] [IsSeparated q] :
    (K ⊗[R] (F (q := q) M).obj.obj (op ⊤)) ≃ₗ[K] (G (p := p) N).obj.obj (op ⊤) :=
  LinearEquiv.ofBijective (actualGroundPullbackSectionTensor q p g H.w M N e ⊤)
    (actualGroundPullbackTopSectionsTensor_bijective_of_flat H M N e)

end WP.AlgebraicGeometry.MarkedCurves
