import Papers.WP.Proof.Geometry.ActualModuleHomPullbackTransport
import Papers.WP.Proof.Geometry.ActualIntrinsicMatchingBaseChange

/-! Actual normalization of module morphisms along the literal
composite inverse-image paths of original schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves

variable {V U Z X : Scheme.{0}} {M N : X.Modules}

/-- The actual local morphism pulled to the scheme composite along a
specified path. -/
def actualPullbackPathMap (l : V ⟶ U) (u : U ⟶ X)
    (a : (Scheme.Modules.pullback u).obj M ⟶ (Scheme.Modules.pullback u).obj N) :
    (Scheme.Modules.pullback (l ≫ u)).obj M ⟶ (Scheme.Modules.pullback (l ≫ u)).obj N :=
  (Scheme.Modules.pullbackComp l u).inv.app M ≫ (Scheme.Modules.pullback l).map a ≫
    (Scheme.Modules.pullbackComp l u).hom.app N

/-- Transport a genuine module morphism between inverse images along
equal original scheme morphisms. -/
def actualPullbackPathMapCongr {u v : U ⟶ X} (h : u = v)
    (a : (Scheme.Modules.pullback u).obj M ⟶ (Scheme.Modules.pullback u).obj N) :
    (Scheme.Modules.pullback v).obj M ⟶ (Scheme.Modules.pullback v).obj N :=
  (Scheme.Modules.pullbackCongr h).inv.app M ≫ a ≫ (Scheme.Modules.pullbackCongr h).hom.app N

/-- The normalized genuine local isomorphism pulled through a scheme
composite along the stated original path. -/
def actualPullbackPathIso (l : V ⟶ U) (u : U ⟶ X)
    (a : (Scheme.Modules.pullback u).obj M ≅ (Scheme.Modules.pullback u).obj N) :
    (Scheme.Modules.pullback (l ≫ u)).obj M ≅ (Scheme.Modules.pullback (l ≫ u)).obj N :=
  ((Scheme.Modules.pullbackComp l u).app M).symm ≪≫
    (Scheme.Modules.pullback l).mapIso a ≪≫ (Scheme.Modules.pullbackComp l u).app N

/-- The genuine local isomorphism transported through equality of its
original scheme morphisms. -/
def actualPullbackPathIsoCongr {u v : U ⟶ X} (h : u = v)
    (a : (Scheme.Modules.pullback u).obj M ≅ (Scheme.Modules.pullback u).obj N) :
    (Scheme.Modules.pullback v).obj M ≅ (Scheme.Modules.pullback v).obj N :=
  ((Scheme.Modules.pullbackCongr h).app M).symm ≪≫ a ≪≫ (Scheme.Modules.pullbackCongr h).app N

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2200000 in
-- Normalize the two genuine pullback comparisons using the stock three-map associativity.
/-- The actual local pullback paths paste under original scheme
composition. -/
theorem actualPullbackPathMap_comp (k : Z ⟶ V) (l : V ⟶ U) (u : U ⟶ X)
    (a : (Scheme.Modules.pullback u).obj M ⟶ (Scheme.Modules.pullback u).obj N) :
    actualPullbackPathMap k (l ≫ u) (actualPullbackPathMap l u a) =
      actualPullbackPathMap (k ≫ l) u a := by
  let P := Scheme.Modules.pullback k
  let Q := Scheme.Modules.pullback l
  let D := Scheme.Modules.pullback (k ≫ l)
  let C₁ := Scheme.Modules.pullbackComp l u
  let C₂ := Scheme.Modules.pullbackComp k (l ≫ u)
  let C₃ := Scheme.Modules.pullbackComp k l
  let C₄ := Scheme.Modules.pullbackComp (k ≫ l) u
  let M' := (Scheme.Modules.pullback u).obj M
  let N' := (Scheme.Modules.pullback u).obj N
  have hM : C₂.inv.app M ≫ P.map (C₁.inv.app M) = C₄.inv.app M ≫ C₃.inv.app M' := by
    let I₁ := (C₁.app M)
    let I₂ := (C₂.app M)
    let I₃ := (C₃.app M')
    let I₄ := (C₄.app M)
    have h : P.mapIso I₁ ≪≫ I₂ = I₃ ≪≫ I₄ := by
      apply Iso.ext
      exact pullbackComp_assoc k l u M
    exact congrArg Iso.inv h
  have hN : P.map (C₁.hom.app N) ≫ C₂.hom.app N = C₃.hom.app N' ≫ C₄.hom.app N :=
    pullbackComp_assoc k l u N
  have hA : P.map (Q.map a) ≫ C₃.hom.app N' = C₃.hom.app M' ≫ D.map a := C₃.hom.naturality a
  change C₂.inv.app M ≫ P.map (C₁.inv.app M ≫ Q.map a ≫ C₁.hom.app N) ≫ C₂.hom.app N =
    C₄.inv.app M ≫ D.map a ≫ C₄.hom.app N
  simp only [P.map_comp, Category.assoc (obj := Z.Modules)]
  rw [reassoc_of% hM, hN, reassoc_of% hA, Iso.inv_hom_id_app_assoc]

/-- An actual local pullback path respects equality of the original
base map. -/
theorem actualPullbackPathMap_congr_right (l : V ⟶ U) {u v : U ⟶ X} (h : u = v)
    (a : (Scheme.Modules.pullback u).obj M ⟶ (Scheme.Modules.pullback u).obj N) :
    actualPullbackPathMap l v (actualPullbackPathMapCongr h a) =
      actualPullbackPathMapCongr (congrArg (fun j ↦ l ≫ j) h) (actualPullbackPathMap l u a) := by
  subst v
  change actualPullbackPathMap l u ((𝟙 _) ≫ a ≫ 𝟙 _) =
    (𝟙 _) ≫ actualPullbackPathMap l u a ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

/-- An actual local pullback path respects equality of the refining
scheme map. -/
theorem actualPullbackPathMap_congr_left {l k : V ⟶ U} (h : l = k) (u : U ⟶ X)
    (a : (Scheme.Modules.pullback u).obj M ⟶ (Scheme.Modules.pullback u).obj N) :
    actualPullbackPathMap k u a =
      actualPullbackPathMapCongr (congrArg (fun j ↦ j ≫ u) h) (actualPullbackPathMap l u a) := by
  subst k
  change actualPullbackPathMap l u a = (𝟙 _) ≫ actualPullbackPathMap l u a ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

/-- Transport through literal equality of original paths respects
composition of those equalities. -/
theorem actualPullbackPathMapCongr_trans {u v w : U ⟶ X} (h : u = v) (k : v = w)
    (a : (Scheme.Modules.pullback u).obj M ⟶ (Scheme.Modules.pullback u).obj N) :
    actualPullbackPathMapCongr k (actualPullbackPathMapCongr h a) =
      actualPullbackPathMapCongr (h.trans k) a := by
  subst v
  subst w
  change (𝟙 _) ≫ ((𝟙 _) ≫ a ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 _) ≫ a ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

/-- Equality transport of a genuine original pullback morphism is
injective. -/
theorem actualPullbackPathMapCongr_injective {u v : U ⟶ X} (h : u = v) :
    Function.Injective (actualPullbackPathMapCongr (M := M) (N := N) h) := by
  subst v
  intro a b e
  change (𝟙 _) ≫ a ≫ 𝟙 _ = (𝟙 _) ≫ b ≫ 𝟙 _ at e
  simpa only [Category.id_comp, Category.comp_id] using e

/-- The open square equation on actual iterative pullbacks is the
same equation after the canonical normalization of both paths. -/
theorem actualPullbackPathMap_square {U' : Scheme.{0}} (l : V ⟶ U) (u : U ⟶ X)
    (k : V ⟶ U') (v : U' ⟶ X) (h : k ≫ v = l ≫ u)
    (a : (Scheme.Modules.pullback u).obj M ⟶ (Scheme.Modules.pullback u).obj N)
    (b : (Scheme.Modules.pullback v).obj M ⟶ (Scheme.Modules.pullback v).obj N)
    (H : (inverseImagePathIso u l v k h).hom.app M ≫ (Scheme.Modules.pullback l).map a =
      (Scheme.Modules.pullback k).map b ≫ (inverseImagePathIso u l v k h).hom.app N) :
    actualPullbackPathMap l u a = actualPullbackPathMapCongr h (actualPullbackPathMap k v b) := by
  let P₁ := Scheme.Modules.pullback l
  let P₂ := Scheme.Modules.pullback k
  let A := Scheme.Modules.pullbackComp l u
  let B := Scheme.Modules.pullbackComp k v
  let E := Scheme.Modules.pullbackCongr h
  change (B.hom.app M ≫ E.hom.app M ≫ A.inv.app M) ≫ P₁.map a =
    P₂.map b ≫ B.hom.app N ≫ E.hom.app N ≫ A.inv.app N at H
  change A.inv.app M ≫ P₁.map a ≫ A.hom.app N =
    E.inv.app M ≫ (B.inv.app M ≫ P₂.map b ≫ B.hom.app N) ≫ E.hom.app N
  apply (cancel_epi (E.hom.app M)).1
  apply (cancel_epi (B.hom.app M)).1
  apply (cancel_mono (A.inv.app N)).1
  simp only [Category.assoc (obj := V.Modules), Iso.hom_inv_id_app_assoc]
  have hId : P₁.map a ≫ 𝟙 (P₁.obj ((Scheme.Modules.pullback u).obj N)) = P₁.map a :=
    Category.comp_id (P₁.map a)
  have hi : A.hom.app N ≫ A.inv.app N = 𝟙 (P₁.obj ((Scheme.Modules.pullback u).obj N)) :=
    Iso.hom_inv_id_app A N
  rw [hi, hId]
  simpa only [Category.assoc (obj := V.Modules)] using H

end WP.AlgebraicGeometry.MarkedCurves
