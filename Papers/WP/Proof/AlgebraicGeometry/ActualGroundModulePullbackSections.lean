import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleSheaf

/-! The unit of the actual scheme-module pullback adjunction supplies
the exact section map and its naturality over an arbitrary affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.CurveGenus
open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The original scheme module sheaf regarded as modules over the actual affine ground ring. -/
def affineGroundModuleSheafFunctor {R : Type} [CommRing R] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) : X.Modules ⥤ TopCat.Sheaf (ModuleCat R) X :=
  SheafOfModules.forgetToSheafModuleCat X.ringCatSheaf (op ⊤)
    (initialOpOfTerminal isTerminalTop) ⋙
  sheafCompose (Opens.grothendieckTopology X)
    (ModuleCat.restrictScalars (GroundSections.constants q).hom)

theorem affineGroundModuleSheafFunctor_smul {R : Type} [CommRing R] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) (M : X.Modules) (U : X.Opens)
    (r : R) (s : ((affineGroundModuleSheafFunctor q).obj M).obj.obj (op U)) :
    r • s = (affineGroundConstants q U r) • (show Γ(M,U) from s) := by
  change (X.presheaf.map ((initialOpOfTerminal isTerminalTop).to (op U))
    (GroundSections.constants q r)) • (show Γ(M,U) from s) = _
  have hm : (initialOpOfTerminal isTerminalTop).to (op U) =
      (homOfLE (show U ≤ ⊤ from le_top)).op := Subsingleton.elim _ _
  rw [hm]
  have hc := affineGroundConstants_restrict q (show U ≤ ⊤ from le_top)
  have ht : affineGroundConstants q ⊤ = GroundSections.constants q := by
    rw [affineGroundConstants, GroundSections.constants]
    exact congrArg (fun w => (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ w) q.appLE_eq_app
  rw [ht] at hc
  exact congrArg (fun w : CommRingCat.of R ⟶ Γ(X,U) => (w r) • (show Γ(M,U) from s)) hc

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X)
variable (h : g ≫ q = p ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)))

include h in
theorem affineGroundConstants_app (U : X.Opens) :
    affineGroundConstants q U ≫ g.app U =
      CommRingCat.ofHom (algebraMap R K) ≫ affineGroundConstants p (g ⁻¹ᵁ U) := by
  let u := Spec.map (CommRingCat.ofHom (algebraMap R K))
  change g ≫ q = p ≫ u at h
  have hc : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ u.appTop =
      CommRingCat.ofHom (algebraMap R K) ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).inv := by
    apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of K)).hom).mp
    rw [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  calc
    _ = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (g ≫ q).appLE ⊤ (g ⁻¹ᵁ U) (by simp) := by
      rw [affineGroundConstants, Category.assoc, g.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    _ = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (p ≫ u).appLE ⊤ (g ⁻¹ᵁ U) (by simp) := by
      congr 1
      rw [Scheme.Hom.comp_appLE, Scheme.Hom.comp_appLE]
      exact congrArg (fun a : Y ⟶ Spec (CommRingCat.of R) =>
        a.appLE ⊤ (g ⁻¹ᵁ U) (by simp)) h
    _ = _ := by
      rw [Scheme.Hom.comp_appLE, ← Category.assoc, hc, Category.assoc]
      rfl

variable (M : X.Modules) (N : Y.Modules)
    (e : (Scheme.Modules.pullback g).obj M ⟶ N)

private abbrev sectionAdjunctionMap : M ⟶ (Scheme.Modules.pushforward g).obj N :=
  (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv M N e

/-- The pullback of a section is the original adjunction unit followed by
the chosen morphism from the actual pullback. -/
def actualGroundPullbackSection (U : X.Opens) :
    ((affineGroundModuleSheafFunctor q).obj M).obj.obj (op U) →ₛₗ[algebraMap R K]
      ((affineGroundModuleSheafFunctor p).obj N).obj.obj (op (g ⁻¹ᵁ U)) where
  toFun s := (sectionAdjunctionMap g M N e).app U s
  map_add' := map_add _
  map_smul' r s := by
    let μ := sectionAdjunctionMap g M N e
    let t : ((affineGroundModuleSheafFunctor p).obj N).obj.obj (op (g ⁻¹ᵁ U)) := μ.app U s
    have hc : g.app U (affineGroundConstants q U r) =
        affineGroundConstants p (g ⁻¹ᵁ U) (algebraMap R K r) := by
      exact ConcreteCategory.congr_hom (affineGroundConstants_app q p g h U) r
    change μ.app U (r • s) = (algebraMap R K r) • t
    calc
      _ = μ.app U (affineGroundConstants q U r • (show Γ(M,U) from s)) :=
        congrArg (μ.app U) (affineGroundModuleSheafFunctor_smul q M U r s)
      _ = g.app U (affineGroundConstants q U r) • (show Γ(N,g ⁻¹ᵁ U) from t) :=
        μ.app_smul (affineGroundConstants q U r) s
      _ = affineGroundConstants p (g ⁻¹ᵁ U) (algebraMap R K r) • (show Γ(N,g ⁻¹ᵁ U) from t) :=
        congrArg (fun a : Γ(Y,g ⁻¹ᵁ U) => a • (show Γ(N,g ⁻¹ᵁ U) from t)) hc
      _ = _ := (affineGroundModuleSheafFunctor_smul p N (g ⁻¹ᵁ U) (algebraMap R K r) t).symm

/-- The section map retains each literal restriction to a smaller original open. -/
theorem actualGroundPullbackSection_restrict {U V : X.Opens} (i : V ≤ U)
    (s : ((affineGroundModuleSheafFunctor q).obj M).obj.obj (op U)) :
    actualGroundPullbackSection q p g h M N e V (M.presheaf.map (homOfLE i).op s) =
      N.presheaf.map ((Opens.map g.base).map (homOfLE i)).op
        (actualGroundPullbackSection q p g h M N e U s) := by
  exact ConcreteCategory.congr_hom ((sectionAdjunctionMap g M N e).mapPresheaf.naturality
    (homOfLE i).op) s

end WP.AlgebraicGeometry.MarkedCurves
