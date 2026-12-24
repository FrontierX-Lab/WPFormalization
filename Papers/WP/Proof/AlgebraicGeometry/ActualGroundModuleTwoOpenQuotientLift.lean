import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleTwoOpenLift
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleAffineBaseChange

/-! Surjective difference on a two-open cover permits global section lifting
over any quotient of the original affine ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {X Y : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of B)} {f : Y ⟶ X}
  (H : IsPullback f p q (Spec.map (CommRingCat.ofHom (algebraMap R B))))
  (M : X.Modules) [M.IsQuasicoherent] (N : Y.Modules)
  (e : (Scheme.Modules.pullback f).obj M ⟶ N) [IsIso e]
  (U : Bool → X.Opens)

private abbrev F := (affineGroundModuleSheafFunctor q).obj M
private abbrev G := (affineGroundModuleSheafFunctor p).obj N
private abbrev d := actualTwoOpenDifference (F (q := q) M) U
private abbrev overlap := (F (q := q) M).obj.obj (op (U false ⊓ U true))

set_option maxHeartbeats 1250000 in
-- The two actual affine tensor comparisons and the kernel use different section modules.
/-- The exact difference sequence on two actual affine opens lifts every
original global section across a quotient of its coefficient ring. -/
theorem actualGroundPullbackTopSections_surjective_of_twoOpenDifference_surjective
    (hU : iSup U = ⊤) (hAff : ∀ b, IsAffineOpen (U b))
    (hOverlap : IsAffineOpen (U false ⊓ U true))
    [Module.Flat R (overlap (q := q) M U)]
    (hr : Function.Surjective (algebraMap R B))
    (hd : Function.Surjective (d (q := q) M U)) :
    Function.Surjective (actualGroundPullbackSection q p f H.w M N e ⊤) := by
  let V := fun b => f ⁻¹ᵁ U b
  let d₀ := d (q := q) M U
  let d₁ := actualTwoOpenDifference (G (p := p) N) V
  let E (b : Bool) := LinearEquiv.ofBijective
    (actualGroundPullbackSectionTensor q p f H.w M N e (U b))
    (actualGroundPullbackSectionTensor_bijective_of_affine H M N e _ (hAff b))
  let E₀ := (TensorProduct.prodRight R B B _ _).trans ((E false).prodCongr (E true))
  let E₁ := LinearEquiv.ofBijective
    (actualGroundPullbackSectionTensor q p f H.w M N e (U false ⊓ U true))
    (actualGroundPullbackSectionTensor_bijective_of_affine H M N e _ hOverlap)
  have hCom (z : B ⊗[R] _) : E₁ (d₀.lTensor B z) = d₁ (E₀ z) :=
    actualGroundPullbackTwoOpenTensor_difference q p f H.w M N e U z
  let j := d₀.kerLTensorEquivOfSurjective hd B
  intro s
  let a (i : Bool) :=
    ((G (p := p) N).obj.map ((Opens.map f.base).map
      (homOfLE (show U i ≤ ⊤ from le_top))).op).hom s
  have hs : d₁ (a false, a true) = 0 := by
    change ((G (p := p) N).obj.map
      (homOfLE (show V false ⊓ V true ≤ V true from inf_le_right)).op).hom (a true) -
      ((G (p := p) N).obj.map
      (homOfLE (show V false ⊓ V true ≤ V false from inf_le_left)).op).hom (a false) = 0
    apply sub_eq_zero.mpr
    have h :
        (G (p := p) N).obj.map ((Opens.map f.base).map
          (homOfLE (show U true ≤ ⊤ from le_top))).op ≫
        (G (p := p) N).obj.map
          (homOfLE (show V false ⊓ V true ≤ V true from inf_le_right)).op =
        (G (p := p) N).obj.map ((Opens.map f.base).map
          (homOfLE (show U false ≤ ⊤ from le_top))).op ≫
        (G (p := p) N).obj.map
          (homOfLE (show V false ⊓ V true ≤ V false from inf_le_left)).op := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (G (p := p) N).obj.map (Subsingleton.elim _ _)
    exact ConcreteCategory.congr_hom h s
  let z : (d₀.lTensor B).ker := ⟨E₀.symm (a false, a true), E₁.injective (by
    rw [hCom, E₀.apply_symm_apply, map_zero]
    exact hs)⟩
  obtain ⟨x, hx⟩ := TensorProduct.mk_surjective R d₀.ker B hr (j z)
  have hsymm : j.symm ((1 : B) ⊗ₜ[R] x) = z :=
    (congrArg j.symm hx).trans (j.symm_apply_apply z)
  have hpair : E₀ ((1 : B) ⊗ₜ[R] x.val) = (a false, a true) := by
    have hval : (1 : B) ⊗ₜ[R] x.val = z.val := by
      simpa only [j, LinearMap.tensorKerEquivOfSurjective_symm_tmul]
        using (congrArg (fun w : (d₀.lTensor B).ker => w.val) hsymm)
    rw [hval]
    exact E₀.apply_symm_apply _
  obtain ⟨b, h₀, h₁⟩ :=
    exists_topSection_of_actualTwoOpenDifference_zero (F (q := q) M) U hU x.property
  refine ⟨b, ?_⟩
  apply (G (p := p) N).eq_of_locally_eq' V ⊤ (fun _ => homOfLE le_top)
    (f.iSup_preimage_eq_top hU).ge
  intro i
  have hrest := actualGroundPullbackSection_restrict q p f H.w M N e
    (show U i ≤ ⊤ from le_top) b
  change ((G (p := p) N).obj.map
    ((Opens.map f.base).map (homOfLE (show U i ≤ ⊤ from le_top))).op).hom
      (actualGroundPullbackSection q p f H.w M N e ⊤ b) = a i
  refine hrest.symm.trans ?_
  cases i
  · refine (congrArg (actualGroundPullbackSection q p f H.w M N e (U false)) h₀).trans ?_
    have h := congrArg Prod.fst hpair
    change actualGroundPullbackSectionTensor q p f H.w M N e (U false)
      ((1 : B) ⊗ₜ[R] x.val.1) = a false at h
    simpa only [actualGroundPullbackSectionTensor_tmul, one_smul] using h
  · refine (congrArg (actualGroundPullbackSection q p f H.w M N e (U true)) h₁).trans ?_
    have h := congrArg Prod.snd hpair
    change actualGroundPullbackSectionTensor q p f H.w M N e (U true)
      ((1 : B) ⊗ₜ[R] x.val.2) = a true at h
    simpa only [actualGroundPullbackSectionTensor_tmul, one_smul] using h

variable [IsLocalRing R]
  {p₀ : Y ⟶ Spec (CommRingCat.of (IsLocalRing.ResidueField R))}
  (H₀ : IsPullback f p₀ q
    (Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R)))))

include H₀ e

set_option maxHeartbeats 950000 in
-- Compare the actual residue difference with both original section modules.
/-- The actual difference of two affine opens is surjective on a local
ground if its finite cokernel vanishes at the actual residue fibre. -/
theorem actualGroundTwoOpenDifference_surjective_of_residueH1_zero
    (hU : iSup U = ⊤) (hAff : ∀ b, IsAffineOpen (U b))
    (hOverlap : IsAffineOpen (U false ⊓ U true))
    [Module.Finite R (overlap (q := q) M U ⧸ (d (q := q) M U).range)]
    [HasExt.{0} (AdditiveSheaves Y)]
    (hH1 : Subsingleton (((SheafOfModules.toSheaf Y.ringCatSheaf).obj N).H 1)) :
    Function.Surjective (d (q := q) M U) := by
  let k := IsLocalRing.ResidueField R
  let V := fun b => f ⁻¹ᵁ U b
  let d₀ := d (q := q) M U
  let G₀ := (affineGroundModuleSheafFunctor p₀).obj N
  let d₁ := actualTwoOpenDifference G₀ V
  let E (b : Bool) := LinearEquiv.ofBijective
    (actualGroundPullbackSectionTensor q p₀ f H₀.w M N e (U b))
    (actualGroundPullbackSectionTensor_bijective_of_affine H₀ M N e _ (hAff b))
  let E₀ := (TensorProduct.prodRight R k k _ _).trans ((E false).prodCongr (E true))
  let E₁ := LinearEquiv.ofBijective
    (actualGroundPullbackSectionTensor q p₀ f H₀.w M N e (U false ⊓ U true))
    (actualGroundPullbackSectionTensor_bijective_of_affine H₀ M N e _ hOverlap)
  have hCom (z : k ⊗[R] _) : E₁ (d₀.lTensor k z) = d₁ (E₀ z) :=
    actualGroundPullbackTwoOpenTensor_difference q p₀ f H₀.w M N e U z
  have h : Function.Surjective (d₀.lTensor k) := by
    intro z
    obtain ⟨a, b, hab⟩ := exists_twoOpenCech_difference_of_nativeH1_zero
      ((forgetCoefficients (J := Opens.grothendieckTopology Y)).obj G₀) hH1 V
      (f.iSup_preimage_eq_top hU) (E₁ z)
    exact ⟨E₀.symm (a, b), E₁.injective (by rw [hCom, E₀.apply_symm_apply]; exact hab)⟩
  have hQ : Subsingleton (overlap (q := q) M U ⧸ d₀.range) := by
    apply (IsLocalRing.subsingleton_tensorProduct (R := R)).mp
    have hExact := lTensor_exact k d₀.exact_map_mkQ_range d₀.range.mkQ_surjective
    refine (subsingleton_iff_forall_eq 0).mpr fun z => ?_
    obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective k d₀.range.mkQ_surjective z
    obtain ⟨x, rfl⟩ := h y
    exact hExact.apply_apply_eq_zero x
  apply LinearMap.range_eq_top.mp
  by_contra hTop
  exact (not_nontrivial_iff_subsingleton.mpr hQ)
    (Submodule.Quotient.nontrivial_iff.mpr (by simpa [ne_comm] using hTop))

end WP.AlgebraicGeometry.MarkedCurves
