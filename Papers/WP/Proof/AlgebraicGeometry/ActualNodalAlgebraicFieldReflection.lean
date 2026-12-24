import Papers.WP.Proof.AlgebraicGeometry.ActualAffineFiniteCoefficientSchemeModel
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageEtaleChartSpan
import Papers.WP.Proof.AlgebraicGeometry.ActualLocalFieldDescent
import Papers.WP.Proof.AlgebraicGeometry.FiniteCoefficientAffineLimit
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Jacobson.Ring

/-! Node charts over algebraic field extensions descend to an original
field of characteristic zero. The source and both étale legs use the same
finite coefficient stage. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

private abbrev coeffBase (K L : Type) [Field K] [CommRing L] [Algebra K L] (s : Finset L) :=
  affineFiniteCoefficientAlgebra K L s

private abbrev coeffGround (K L : Type) [Field K] [CommRing L] [Algebra K L] (s : Finset L) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (coeffBase K L s)))

private theorem coeffGround_etale (s : Finset L) : Etale (coeffGround K L s) := by
  let B := coeffBase K L s
  let : Field B := (Subalgebra.isField_of_algebraic (A := B)).toField
  let : Algebra.FiniteType K B := Algebra.FiniteType.adjoin_of_finite (Finset.finite_toSet s)
  let : FiniteDimensional K B := finite_of_finite_type_of_isJacobsonRing K B
  let : Algebra.IsSeparable K B := inferInstance
  let : Algebra.FormallyEtale K B := Algebra.FormallyEtale.of_isSeparable K B
  have h : Algebra.Etale K B :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr h)

private theorem nodeGround_lfp (K : Type) [Field K] :
    LocallyOfFinitePresentation (nodeGround K) := by
  let : LocallyOfFiniteType (nodeGround K) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  infer_instance

private abbrev stagePullback {S X B : Scheme.{0}} (s : S ⟶ B) (p : X ⟶ B) : PullbackCone s p :=
  pullback.cone s p

private theorem stagePullback_isPullback {S X B : Scheme.{0}} (s : S ⟶ B) (p : X ⟶ B) :
    IsPullback (stagePullback s p).fst (stagePullback s p).snd s p :=
  IsPullback.of_hasPullback s p

set_option maxHeartbeats 2500000 in
-- Read the original point after descending both genuine maps through the same coefficient diagram.
private theorem nodeNeighbourhood_of_algebraicFieldPullback
    {X Y : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of K)} [LocallyOfFinitePresentation p]
    {pL : Y ⟶ Spec (CommRingCat.of L)} {g : Y ⟶ X}
    (H : IsPullback g pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    {y : Y} (c : NodeNeighbourhood pL y) : Nonempty (NodeNeighbourhood p (g y)) := by
  classical
  let b := Spec.map (CommRingCat.ofHom (algebraMap K L))
  obtain ⟨V, hV, hu, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (by simp : c.point ∈ (⊤ : c.U.Opens))
  let U : Scheme.{0} := V.toScheme
  let j : U ⟶ c.U := V.ι
  let u : U := ⟨c.point, hu⟩
  let : IsAffine U := hV
  let : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion V.ι)
  let : Etale c.toCurve := c.curveEtale
  let : Etale c.toNode := c.nodeEtale
  let : LocallyOfFinitePresentation pL := MorphismProperty.of_isPullback H inferInstance
  let v : U ⟶ Spec (CommRingCat.of L) := j ≫ c.toCurve ≫ pL
  let : LocallyOfFinitePresentation v := by dsimp only [v]; infer_instance
  obtain ⟨s, W, r, hW, hr, E, hE⟩ := exists_actualAffineFiniteCoefficientSchemeModel (K := K) v
  let : IsAffine W := hW
  let : LocallyOfFinitePresentation r := hr
  let C := affineFiniteCoefficientSchemeCone K L
  let F := (affineFiniteCoefficientRingDiagram K L).op ⋙ Scheme.Spec
  let I := Over (op s)
  let D : I ⥤ Scheme.{0} := Over.forget (op s) ⋙ F
  let t : D ⟶ (Functor.const I).obj (F.obj (op s)) := {
    app := fun a => F.map a.hom
    naturality := by
      intro a a' m
      change F.map m.left ≫ F.map a'.hom = F.map a.hom ≫ 𝟙 _
      rw [← F.map_comp, Over.w, Category.comp_id] }
  let C' : Cone D := C.whisker (Over.forget (op s))
  let q : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of (coeffBase K L s)) := C.π.app (op s)
  have hq (i : I) : C'.π.app i ≫ t.app i = q := C.w i.hom
  have hC : IsLimit C' := (Functor.Initial.isLimitWhiskerEquiv (Over.forget (op s)) C).symm
    (affineFiniteCoefficientSchemeCone_isLimit K L)
  let _ (i : I) : IsAffine (D.obj i) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (coeffBase K L i.left.unop))))
  let _ (i : I) : IsLocallyNoetherian (D.obj i) := by
    let : IsNoetherianRing (coeffBase K L i.left.unop) :=
      affineFiniteCoefficientAlgebra_isNoetherian K L i.left.unop
    exact inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of (coeffBase K L i.left.unop))))
  let _ {i i' : I} (a : i ⟶ i') : IsAffineHom (D.map a) := isAffineHom_of_isAffine _
  let : IsAffineHom r := isAffineHom_of_isAffine r
  have hqK : q ≫ coeffGround K L s = b := by
    change Spec.map (CommRingCat.ofHom (algebraMap (coeffBase K L s) L)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (coeffBase K L s))) = b
    rw [← Spec.map_comp]
    rfl
  have htK (i : I) : t.app i ≫ coeffGround K L s = coeffGround K L i.left.unop := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    rfl
  let X₀ : Bool → Scheme.{0} := fun l => Bool.rec (motive := fun _ => Scheme.{0}) X (NodeModel K) l
  let p₀ (l : Bool) : X₀ l ⟶ Spec (CommRingCat.of K) :=
    Bool.rec (motive := fun a => X₀ a ⟶ Spec (CommRingCat.of K)) p (nodeGround K) l
  let Y₀ : Bool → Scheme.{0} := fun l => Bool.rec (motive := fun _ => Scheme.{0}) Y (NodeModel L) l
  let P (l : Bool) : Y₀ l ⟶ Spec (CommRingCat.of L) :=
    Bool.rec (motive := fun a => Y₀ a ⟶ Spec (CommRingCat.of L)) pL (nodeGround L) l
  let G (l : Bool) : Y₀ l ⟶ X₀ l := Bool.rec (motive := fun a => Y₀ a ⟶ X₀ a)
    g (nodeModelFieldProjection K L (algebraMap K L)) l
  have HP (l : Bool) : IsPullback (G l) (P l) (p₀ l) b := by
    cases l
    · exact H
    · exact nodeModelFieldProjection_isPullback K L (algebraMap K L)
  let M (l : Bool) : U ⟶ Y₀ l := Bool.rec (motive := fun a => U ⟶ Y₀ a)
    (j ≫ c.toCurve) (j ≫ c.toNode) l
  have hM (l : Bool) : M l ≫ P l = v := by
    cases l
    · exact Category.assoc _ _ _
    · change (j ≫ c.toNode) ≫ nodeGround L = v
      rw [Category.assoc, ← c.ground_square]
  let _ (l : Bool) : Etale (M l) := by
    cases l
    · exact inferInstanceAs (Etale (j ≫ c.toCurve))
    · exact inferInstanceAs (Etale (j ≫ c.toNode))
  let hp₀ (l : Bool) : LocallyOfFinitePresentation (p₀ l) := by
    cases l
    · exact inferInstanceAs (LocallyOfFinitePresentation p)
    · exact nodeGround_lfp K
  let p' (l : Bool) := (stagePullback (coeffGround K L s) (p₀ l)).fst
  let d (l : Bool) := (stagePullback (coeffGround K L s) (p₀ l)).snd
  have Hbase (l : Bool) : IsPullback (p' l) (d l) (coeffGround K L s) (p₀ l) :=
    stagePullback_isPullback (coeffGround K L s) (p₀ l)
  let _ (l : Bool) : LocallyOfFinitePresentation (p' l) :=
    MorphismProperty.of_isPullback (Hbase l).flip (hp₀ l)
  let B (l : Bool) := stagePullback q (p' l)
  have HP' (l : Bool) :
      IsPullback (B l).fst ((B l).snd ≫ d l) b (p₀ l) := by
    rw [← hqK]
    exact (stagePullback_isPullback q (p' l)).paste_vert (Hbase l)
  let e (l : Bool) := (HP' l).isoIsPullback _ _ (HP l).flip
  have heP (l : Bool) : (e l).hom ≫ P l = (B l).fst :=
    (HP' l).isoIsPullback_hom_fst _ _ (HP l).flip
  have heG (l : Bool) : (e l).hom ≫ G l = (B l).snd ≫ d l :=
    (HP' l).isoIsPullback_hom_snd _ _ (HP l).flip
  let f (l : Bool) : pullback q r ⟶ (B l).pt := E.inv ≫ M l ≫ (e l).inv
  have hf (l : Bool) : f l ≫ (B l).fst = pullback.fst q r := by
    rw [← heP l]
    simp [f, hM l, ← hE]
    rfl
  let _ (l : Bool) : Etale (f l) := by dsimp only [f]; infer_instance
  obtain ⟨k, a, ha, hb, hc⟩ := exists_actualFiniteStageEtaleChartSpan D t r p' C' q hq hC f hf
  let τ := t.app k
  let A := pullback τ r
  let z : A := (actualBaseChangedAffineTransitionCone D t r C' q hq).π.app k (E.hom u)
  let B' (l : Bool) := stagePullback τ (p' l)
  let d' (l : Bool) := (B' l).snd ≫ d l
  have H' (l : Bool) :
      IsPullback (B' l).fst (d' l) (coeffGround K L k.left.unop) (p₀ l) := by
    rw [← htK k]
    exact (stagePullback_isPullback τ (p' l)).paste_vert (Hbase l)
  have hd' (l : Bool) : Etale (d' l) := MorphismProperty.of_isPullback (H' l)
    (coeffGround_etale (K := K) k.left.unop)
  let T (l : Bool) := a l ≫ d' l
  have hEtale (l : Bool) : Etale (T l) :=
    MorphismProperty.comp_mem (@Etale) (a l) (d' l) (ha l) (hd' l)
  have hGround (l : Bool) : T l ≫ p₀ l = pullback.fst τ r ≫ coeffGround K L k.left.unop := by
    rw [Category.assoc, ← (H' l).w, ← Category.assoc]
    have hProj : a l ≫ (B' l).fst = pullback.fst τ r := hb l
    exact congrArg (fun m : A ⟶ D.obj k => m ≫ coeffGround K L k.left.unop) hProj
  have hRead (l : Bool) : T l z = G l (M l u) := by
    let θ := (actualBaseChangedAffineTransitionCone D t (p' l) C' q hq).π.app k
    have hθ : θ ≫ d' l = (e l).hom ≫ G l := by
      rw [heG l]
      exact pullback.lift_snd_assoc _ _ _ _
    let η := (actualBaseChangedAffineTransitionCone D t r C' q hq).π.app k
    have hp : E.hom ≫ η ≫ T l = M l ≫ G l := by
      calc
        E.hom ≫ η ≫ T l = E.hom ≫ (η ≫ a l) ≫ d' l := by simp [T, Category.assoc]
        _ = E.hom ≫ (f l ≫ θ) ≫ d' l := by rw [hc l]
        _ = M l ≫ G l := by simp [Category.assoc, hθ, f]
    exact congrArg (fun h : U ⟶ X₀ l => h u) hp
  refine ⟨{
    U := A
    toCurve := T false
    toNode := T true
    curveEtale := hEtale false
    nodeEtale := hEtale true
    point := z
    curve_point := ?_
    origin_point := ?_
    ground_square := (hGround false).trans (hGround true).symm }⟩
  · rw [hRead false]
    change g (c.toCurve c.point) = g y
    rw [c.curve_point]
  · rw [hRead true]
    change nodeModelFieldProjection K L (algebraMap K L) (c.toNode c.point) = nodeOrigin K
    exact (nodeModelFieldProjection_eq_origin_iff K L (algebraMap K L) _).mpr c.origin_point

/-- The actual nodality condition descends along an algebraic extension
of a field of characteristic zero. -/
theorem actualAtWorstNodal_of_algebraicFieldPullback
    {X Y : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of K)} [LocallyOfFinitePresentation p]
    {pL : Y ⟶ Spec (CommRingCat.of L)} {g : Y ⟶ X}
    (H : IsPullback g pL p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (h : AtWorstNodal pL) : AtWorstNodal p := by
  classical
  intro x
  by_cases hn : ∃ y : Y, g y = x ∧ Nonempty (NodeNeighbourhood pL y)
  · obtain ⟨y, hy, ⟨c⟩⟩ := hn
    exact Or.inr (hy ▸ nodeNeighbourhood_of_algebraicFieldPullback H c)
  · exact Or.inl (smoothAt_of_algebraicFieldPullback_at_fibre H x fun y hy =>
      (h y).resolve_right fun hNode => hn ⟨y, hy, hNode⟩)

end WP.AlgebraicGeometry.MarkedCurves
