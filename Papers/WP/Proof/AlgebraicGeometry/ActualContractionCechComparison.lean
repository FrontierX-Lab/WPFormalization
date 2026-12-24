import Papers.WP.Proof.AlgebraicGeometry.ActualAcyclicCoverNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualNativeStructureH1AffineFlatChange

/-! The original contraction identifies the actual Čech complexes and the
native structure H¹ of an acyclic Zariski cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {E X : Scheme.{0}} {K : Type} [CommRing K] (c : E ⟶ X) (f : X ⟶ Spec (CommRingCat.of K))

private abbrev F := affineGroundStructureModuleSheaf f
private abbrev G := affineGroundStructureModuleSheaf (c ≫ f)

/-- The actual section pullback is linear over the common original coefficient ring. -/
def actualContractionOpenSectionsLinearMap (U : X.Opens) :
    (F f).obj.obj (op U) →ₗ[K] (G c f).obj.obj (op (c ⁻¹ᵁ U)) where
  toFun u := c.app U u
  map_add' := map_add (c.app U).hom
  map_smul' b u := by
    change Γ(X, U) at u
    let hU := (homOfLE (show U ≤ ⊤ from le_top)).op
    let hE := (homOfLE (show c ⁻¹ᵁ U ≤ ⊤ from le_top)).op
    change c.app U ((X.presheaf.map hU) (affineGroundConstantsTop f b) * u) =
      (E.presheaf.map hE) (affineGroundConstantsTop (c ≫ f) b) * c.app U u
    rw [map_mul]
    congr 1
    change (X.presheaf.map hU ≫ c.app U) (affineGroundConstantsTop f b) = _
    have h := c.naturality hU
    change X.presheaf.map hU ≫ c.app U = c.appTop ≫ E.presheaf.map hE at h
    rw [h]
    change (E.presheaf.map hE) (c.appTop (affineGroundConstantsTop f b)) = _
    exact congrArg (fun x => (E.presheaf.map hE) x)
      (ConcreteCategory.congr_hom (GroundSections.constants_naturality c f) b)

private abbrev contractionSections (U : X.Opens) [IsIso (c.app U)] :=
  LinearEquiv.ofBijective (actualContractionOpenSectionsLinearMap c f U)
    (ConcreteCategory.bijective_of_isIso (c.app U))

private abbrev res {S : Scheme.{0}} (M : TopCat.Sheaf (ModuleCat.{0} K) S) {U V : S.Opens} (h : V ≤ U) :=
  (M.obj.map (homOfLE h).op).hom

private theorem contractionSections_restrict {U V : X.Opens} [IsIso (c.app U)] [IsIso (c.app V)]
    (h : V ≤ U) (x : (F f).obj.obj (op U)) :
    contractionSections c f V (res (F f) h x) =
      res (G c f) ((Opens.map c.base).monotone h) (contractionSections c f U x) :=
  ConcreteCategory.congr_hom (c.naturality (homOfLE h).op) x

private abbrev coverKernelEquiv {S : Scheme.{0}} (M : TopCat.Sheaf (ModuleCat.{0} K) S)
    {n : ℕ} (U : Fin n → S.Opens) :=
  LinearEquiv.ofEq _ _ (openCoverOneCocycleSubmodule_eq_ker M U)

private abbrev coverKernelDifferential {S : Scheme.{0}} (M : TopCat.Sheaf (ModuleCat.{0} K) S)
    {n : ℕ} (U : Fin n → S.Opens) :=
  (coverKernelEquiv M U).toLinearMap.comp (openCoverZeroLinearDifferential M U)

private def coverKernelQuotientEquiv {S : Scheme.{0}} (M : TopCat.Sheaf (ModuleCat.{0} K) S)
    {n : ℕ} (U : Fin n → S.Opens) : OpenCoverLinearCechH1 M U ≃ₗ[K]
      (LinearMap.ker (openCoverOneLinearDifferential M U)) ⧸ LinearMap.range (coverKernelDifferential M U) :=
  Submodule.Quotient.equiv _ _ (coverKernelEquiv M U) (LinearMap.range_comp _ _).symm

/-- The original contraction identifies Čech one-cohomology on the given
finite cover when it induces isomorphisms on its actual intersections. -/
def actualContractionCechH1Equiv {n : ℕ} (U : Fin n → X.Opens)
    [∀ j, IsIso (c.app (U j))] [∀ j k, IsIso (c.app (U j ⊓ U k))]
    [∀ j k l, IsIso (c.app (CechTripleOpen U j k l))] :
    OpenCoverLinearCechH1 (F f) U ≃ₗ[K] OpenCoverLinearCechH1 (G c f) (fun j => c ⁻¹ᵁ U j) := by
  let V := fun j => c ⁻¹ᵁ U j
  let e₀ := LinearEquiv.piCongrRight fun j : Fin n => contractionSections c f (U j)
  let e₁ := LinearEquiv.piCongrRight fun j : Fin n =>
    LinearEquiv.piCongrRight fun k : Fin n => contractionSections c f (U j ⊓ U k)
  let e₂ := LinearEquiv.piCongrRight fun j : Fin n =>
    LinearEquiv.piCongrRight fun k : Fin n => LinearEquiv.piCongrRight fun l : Fin n =>
      contractionSections c f (CechTripleOpen U j k l)
  let d := openCoverOneLinearDifferential (F f) U
  let d' := openCoverOneLinearDifferential (G c f) V
  let z := coverKernelDifferential (F f) U
  let z' := coverKernelDifferential (G c f) V
  have h₀ (x : ∀ j, (F f).obj.obj (op (U j))) : e₁ (z x).val = (z' (e₀ x)).val := by
    funext j k
    change contractionSections c f (U j ⊓ U k)
      (res (F f) inf_le_left (x j) - res (F f) inf_le_right (x k)) =
        res (G c f) inf_le_left (contractionSections c f (U j) (x j)) -
        res (G c f) inf_le_right (contractionSections c f (U k) (x k))
    rw [map_sub, contractionSections_restrict c f inf_le_left, contractionSections_restrict c f inf_le_right]
    rfl
  have h₁ (x : ∀ j k, (F f).obj.obj (op (U j ⊓ U k))) : d' (e₁ x) = e₂ (d x) := by
    funext j k l
    let W := CechTripleOpen U j k l
    let h₀ : W ≤ U j ⊓ U k := inf_le_left
    let h₁ : W ≤ U k ⊓ U l := le_inf (inf_le_left.trans inf_le_right) inf_le_right
    let h₂ : W ≤ U j ⊓ U l := le_inf (inf_le_left.trans inf_le_left) inf_le_right
    change res (G c f) ((Opens.map c.base).monotone h₀) (contractionSections c f (U j ⊓ U k) (x j k)) +
      res (G c f) ((Opens.map c.base).monotone h₁) (contractionSections c f (U k ⊓ U l) (x k l)) -
      res (G c f) ((Opens.map c.base).monotone h₂) (contractionSections c f (U j ⊓ U l) (x j l)) =
      contractionSections c f W (res (F f) h₀ (x j k) + res (F f) h₁ (x k l) - res (F f) h₂ (x j l))
    rw [map_sub, map_add, contractionSections_restrict c f h₀, contractionSections_restrict c f h₁,
      contractionSections_restrict c f h₂]
  exact (coverKernelQuotientEquiv (F f) U).trans
    ((cocycleQuotientCongr d d' z z' e₀ e₁ e₂ h₀ h₁).trans (coverKernelQuotientEquiv (G c f) V).symm)

/-- On an actual acyclic cover, native H¹ is its Čech H¹ with the original
coefficient action retained. -/
def actualAcyclicCoverCechLinearEquivStructureH1 {Z : Scheme.{0}}
    (q : Z ⟶ Spec (CommRingCat.of K)) {n : ℕ} (U : Fin n → Z.Opens)
    (hAcyclic : ∀ j, letI := structureHasExt (U j).toScheme; Subsingleton ((structureAb (U j).toScheme).H 1))
    (hCover : iSup U = ⊤) :
    OpenCoverLinearCechH1 (affineGroundStructureModuleSheaf q) U ≃ₗ[K] nativeAffineStructureCohomology q 1 := by
  letI := structureHasExt Z
  let M := affineGroundStructureModuleSheaf q
  let e := openCoverLinearCechH1AddEquiv M U
  let d := actualAcyclicCoverCechAddEquivStructureH1 U hAcyclic hCover
  refine { __ := e.trans d, map_smul' := ?_ }
  intro a x
  change d (e (a • x)) = Sheaf.H.map (coefficientAction M a) 1 (d (e x))
  rw [openCoverLinearCechH1AddEquiv_smul M U a x]
  exact actualAcyclicCoverCechAddEquivStructureH1_naturality U hAcyclic hCover (coefficientAction M a) (e x)

end WP.AlgebraicGeometry.MarkedCurves
