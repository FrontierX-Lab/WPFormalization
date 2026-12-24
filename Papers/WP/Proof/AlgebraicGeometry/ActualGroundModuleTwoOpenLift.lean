import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleTwoOpenCech

/-! Lifting the actual morphism of global sections under compatible
two-open affine residue comparison data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] {X Y : Scheme.{0}}
private abbrev k := IsLocalRing.ResidueField R

variable (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of (k (R := R))))
    (g : Y ⟶ X) (h : g ≫ q = p ≫ Spec.map (CommRingCat.ofHom (algebraMap R (k (R := R)))))
    (M : X.Modules) (N : Y.Modules) (e : (Scheme.Modules.pullback g).obj M ⟶ N)

private abbrev F := (affineGroundModuleSheafFunctor q).obj M
private abbrev G := (affineGroundModuleSheafFunctor p).obj N

/-- If the actual local tensor comparison maps are bijective and the genuine
two-open first Čech cohomology is finite over the local base, the actual
pullback of global sections is surjective when the residue sheaf has zero H¹. -/
theorem actualGroundPullbackTopSections_surjective_of_twoOpenResidueH1_zero
    (U : Bool → X.Opens) (hU : iSup U = ⊤) [HasExt.{0} (AdditiveSheaves Y)]
    (hH1 : Subsingleton (((SheafOfModules.toSheaf Y.ringCatSheaf).obj N).H 1))
    [Module.Flat R ((F q M).obj.obj (op (U false ⊓ U true)))]
    [Module.Finite R (((F q M).obj.obj (op (U false ⊓ U true))) ⧸
      LinearMap.range (actualTwoOpenDifference (F q M) U))]
    (hOpens : ∀ b : Bool,
      Function.Bijective (actualGroundPullbackSectionTensor q p g h M N e (U b)))
    (hOverlap :
      Function.Bijective (actualGroundPullbackSectionTensor q p g h M N e (U false ⊓ U true))) :
    Function.Surjective (actualGroundPullbackSection q p g h M N e ⊤) := by
  let V := fun b => g ⁻¹ᵁ U b
  have hV : iSup V = ⊤ := g.iSup_preimage_eq_top hU
  let τ (b : Bool) := actualGroundPullbackSectionTensor q p g h M N e (U b)
  let τ₁ := actualGroundPullbackSectionTensor q p g h M N e (U false ⊓ U true)
  let e₀ := (TensorProduct.prodRight R (k (R := R)) (k (R := R)) _ _).trans
    ((LinearEquiv.ofBijective (τ false) (hOpens false)).prodCongr
      (LinearEquiv.ofBijective (τ true) (hOpens true)))
  let e₁ := LinearEquiv.ofBijective τ₁ hOverlap
  intro s
  obtain ⟨a,ha⟩ := exists_topSection_lift_of_actualTwoOpenResidueH1_zero
    (F q M) (G p N) U V hU hV hH1 e₀ e₁
    (actualGroundPullbackTwoOpenTensor_difference q p g h M N e U) s
  use a
  let α := actualGroundPullbackSection q p g h M N e
  apply (G p N).eq_of_locally_eq' V ⊤ (fun b => homOfLE (show V b ≤ ⊤ from le_top)) hV.ge
  intro b
  have hr := actualGroundPullbackSection_restrict q p g h M N e (show U b ≤ ⊤ from le_top) a
  change (G p N).obj.map ((Opens.map g.base).map
    (homOfLE (show U b ≤ ⊤ from le_top))).op (α ⊤ a) = _
  refine hr.symm.trans ?_
  cases b
  · have he := congrArg Prod.fst ha
    change actualGroundPullbackSectionTensor q p g h M N e (U false)
      ((1 : k (R := R)) ⊗ₜ[R] _) = _ at he
    rwa [actualGroundPullbackSectionTensor_tmul, one_smul] at he
  · have he := congrArg Prod.snd ha
    change actualGroundPullbackSectionTensor q p g h M N e (U true)
      ((1 : k (R := R)) ⊗ₜ[R] _) = _ at he
    rwa [actualGroundPullbackSectionTensor_tmul, one_smul] at he

end WP.AlgebraicGeometry.MarkedCurves
