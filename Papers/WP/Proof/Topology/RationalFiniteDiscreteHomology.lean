import Math.Topology.RationalHomologyHomotopyEquiv
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
open CategoryTheory Limits AlgebraicTopology
open scoped Simplicial

namespace WP.Topology.RationalHomology

abbrev coefficient : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

/-- The class of the actual singular zero-simplex at x, with its coefficient map. -/
def pointClass (X : Type) [TopologicalSpace X] (x : X) : coefficient ⟶ group X 0 :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  (S.chainComplex coefficient).liftCycles
      (S.ιChainComplex (TopCat.toSSetObj₀Equiv.symm x)) 0 (by simp) (by simp) ≫
    (S.chainComplex coefficient).homologyπ 0

@[reassoc] theorem pointClass_simplicial (X : Type) [TopologicalSpace X] (x : X) :
    pointClass X x ≫ ((TopCat.toSSet.obj (TopCat.of X)).homology₀Iso coefficient).hom =
      Sigma.ι (fun _ ↦ coefficient) (SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm x)) := by
  exact SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom _ coefficient _

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem pointClass_components (X : Type) [TopologicalSpace X] (x : X) :
    pointClass X x ≫ ((TopCat.of X).singularHomology₀Iso coefficient).hom =
      Sigma.ι (fun _ : ZerothHomotopy X ↦ coefficient) (ZerothHomotopy.mk x) := by
  change pointClass X x ≫
    (((TopCat.toSSet.obj (TopCat.of X)).homology₀Iso coefficient).hom ≫
      ((sigmaConst.obj coefficient).mapIso TopCat.zerothHomotopyEquiv.toIso).inv) = _
  rw [← Category.assoc, pointClass_simplicial]
  simp only [sigmaConst_obj_obj, Functor.mapIso_inv, sigmaConst_obj_map, Sigma.ι_comp_map',
    Equiv.toIso_inv_hom_apply, Category.id_comp]
  rw [TopCat.zerothHomotopyEquiv_symm_mk, Equiv.apply_symm_apply]

@[reassoc] theorem pointClass_augmentation (X : Type) [TopologicalSpace X] (x : X) :
    pointClass X x ≫ (TopCat.of X).singularHomology₀ε coefficient = 𝟙 coefficient := by
  exact SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε _ coefficient _

@[reassoc] theorem pointClass_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) : pointClass X x ≫ map f 0 = pointClass Y (f x) := by
  change (_ ≫ _) ≫ HomologicalComplex.homologyMap
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) coefficient) 0 = _
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap,
    SSet.ι_chainComplexMap_f]
  rfl

/-- In a totally disconnected space the true path component remembers its original point. -/
def componentsEquiv (V : Type) [TopologicalSpace V] [TotallyDisconnectedSpace V] :
    ZerothHomotopy V ≃ V where
  toFun := ZerothHomotopy.lift id (fun _ _ p ↦ by
    simpa using TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1)
  invFun := ZerothHomotopy.mk
  left_inv z := by induction z; rfl
  right_inv _ := rfl

@[simp] theorem componentsEquiv_mk (V : Type) [TopologicalSpace V]
    [TotallyDisconnectedSpace V] (v : V) : componentsEquiv V (ZerothHomotopy.mk v) = v := rfl

/-- Genuine zero-homology is the coproduct on the original points of V. -/
def zeroCoproductIso (V : Type) [TopologicalSpace V] [TotallyDisconnectedSpace V] :
    group V 0 ≅ ∐ (fun _ : V ↦ coefficient) :=
  (TopCat.of V).singularHomology₀Iso coefficient ≪≫
    (sigmaConst.obj coefficient).mapIso (componentsEquiv V).toIso

@[reassoc] theorem pointClass_zeroCoproductIso (V : Type) [TopologicalSpace V]
    [TotallyDisconnectedSpace V] (v : V) :
    pointClass V v ≫ (zeroCoproductIso V).hom = Sigma.ι (fun _ : V ↦ coefficient) v := by
  rw [zeroCoproductIso, Iso.trans_hom, ← Category.assoc, pointClass_components]
  simp

/-- A genuine finite coproduct, identified with coordinate vectors. Empty V is allowed. -/
def zeroFiniteIso (V : Type) [TopologicalSpace V] [TotallyDisconnectedSpace V] [Finite V] :
    group V 0 ≅ ModuleCat.of ℚ (V → ℚ) :=
  zeroCoproductIso V ≪≫ (biproduct.isoCoproduct (fun _ : V ↦ coefficient)).symm ≪≫
    ModuleCat.biproductIsoPi _

/-- The actual coordinate vector at v, with no decidable-equality premise. -/
def coordinateSingle (V : Type) (v : V) : ℚ →ₗ[ℚ] (V → ℚ) := by
  classical
  exact LinearMap.single ℚ (fun _ : V ↦ ℚ) v

@[reassoc] theorem pointClass_zeroFiniteIso (V : Type) [TopologicalSpace V]
    [TotallyDisconnectedSpace V] [Finite V] (v : V) :
    pointClass V v ≫ (zeroFiniteIso V).hom = ModuleCat.ofHom (coordinateSingle V v) := by
  classical
  apply (cancel_mono (ModuleCat.biproductIsoPi (fun _ : V ↦ coefficient)).inv).mp
  apply biproduct.hom_ext
  intro w
  simp only [zeroFiniteIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc, biproduct.isoCoproduct_inv,
    pointClass_zeroCoproductIso_assoc, Sigma.ι_comp_desc_assoc]
  rw [ModuleCat.biproductIsoPi_inv_comp_π]
  ext
  by_cases h : v = w
  · subst w
    simp [coordinateSingle]
  · simp [coordinateSingle, h]

lemma isZero_positive_of_totallyDisconnected (V : Type) [TopologicalSpace V]
    [TotallyDisconnectedSpace V] (n : ℕ) (hn : n ≠ 0) : IsZero (group V n) :=
  isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat ℚ) n coefficient
    (TopCat.of V) hn

/-- Actual singular point classes generate H0 of every space. -/
theorem pointClass_hom_ext (X : Type) [TopologicalSpace X] {M : ModuleCat.{0} ℚ}
    {f g : group X 0 ⟶ M} (h : ∀ x : X, pointClass X x ≫ f = pointClass X x ≫ g) : f = g := by
  let e := (TopCat.of X).singularHomology₀Iso coefficient
  apply (cancel_epi e.inv).mp
  apply Sigma.hom_ext
  intro z
  induction z using ZerothHomotopy.rec with
  | mk x =>
    have hp : Sigma.ι (fun _ : ZerothHomotopy X ↦ coefficient) (ZerothHomotopy.mk x) ≫
        e.inv = pointClass X x := by
      rw [← pointClass_components]
      simp [e]
    simpa only [← Category.assoc, hp] using h x

@[reassoc] theorem augmentation_naturality {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) :
    map f 0 ≫ (TopCat.of Y).singularHomology₀ε coefficient =
      (TopCat.of X).singularHomology₀ε coefficient := by
  apply pointClass_hom_ext X
  intro x
  simp only [← Category.assoc, pointClass_map, pointClass_augmentation]

/-- Coordinate summation on an actual finite vertex set, including the empty case. -/
def sumCoordinates (V : Type) [Finite V] : (V → ℚ) →ₗ[ℚ] ℚ := by
  classical
  let : Fintype V := Fintype.ofFinite V
  exact ∑ v : V, LinearMap.proj v

@[simp] theorem sumCoordinates_single (V : Type) [Finite V] (v : V) :
    (sumCoordinates V).comp (coordinateSingle V v) = LinearMap.id := by
  classical
  let : Fintype V := Fintype.ofFinite V
  ext
  simp [sumCoordinates, coordinateSingle, Pi.single_apply]

@[reassoc] theorem zeroFiniteIso_augmentation (V : Type) [TopologicalSpace V]
    [TotallyDisconnectedSpace V] [Finite V] :
    (zeroFiniteIso V).hom ≫ ModuleCat.ofHom (sumCoordinates V) =
      (TopCat.of V).singularHomology₀ε coefficient := by
  apply pointClass_hom_ext V
  intro v
  rw [← Category.assoc, pointClass_zeroFiniteIso]
  simp [← ModuleCat.ofHom_comp, pointClass_augmentation]

/-- The genuine covariant map on finite coordinate vectors. -/
def finitePushforward (V W : Type) [Finite V] (f : V → W) :
    (V → ℚ) →ₗ[ℚ] (W → ℚ) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  exact ∑ v : V, (coordinateSingle W (f v)).comp (LinearMap.proj v)

@[simp] theorem finitePushforward_single (V W : Type) [Finite V] (f : V → W) (v : V) :
    (finitePushforward V W f).comp (coordinateSingle V v) = coordinateSingle W (f v) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  ext w
  have hh : (∑ x : V, if w = f x then (if x = v then (1 : ℚ) else 0) else 0) =
      if w = f v then 1 else 0 := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  simpa [finitePushforward, coordinateSingle, Pi.single_apply] using hh

@[reassoc] theorem zeroFiniteIso_map {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
    [TotallyDisconnectedSpace V] [TotallyDisconnectedSpace W] [Finite V] [Finite W]
    (f : C(V, W)) :
    map f 0 ≫ (zeroFiniteIso W).hom =
      (zeroFiniteIso V).hom ≫ ModuleCat.ofHom (finitePushforward V W f) := by
  apply pointClass_hom_ext V
  intro v
  simp only [← Category.assoc, pointClass_map, pointClass_zeroFiniteIso]
  simp [← ModuleCat.ofHom_comp]

/-- Finite dimensionality is obtained from a true isomorphism or true zero object. -/
theorem finite_of_finite_totallyDisconnected (V : Type) [TopologicalSpace V]
    [TotallyDisconnectedSpace V] [Finite V] (n : ℕ) : Module.Finite ℚ (group V n) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  by_cases hn : n = 0
  · subst n
    exact (zeroFiniteIso V).symm.toLinearEquiv.finiteDimensional
  · let : Subsingleton (group V n) := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_positive_of_totallyDisconnected V n hn)
    infer_instance

theorem finrank_zero_finite (V : Type) [TopologicalSpace V]
    [TotallyDisconnectedSpace V] [Finite V] : Module.finrank ℚ (group V 0) = Nat.card V := by
  classical
  let : Fintype V := Fintype.ofFinite V
  rw [(zeroFiniteIso V).toLinearEquiv.finrank_eq]
  simp

end WP.Topology.RationalHomology
