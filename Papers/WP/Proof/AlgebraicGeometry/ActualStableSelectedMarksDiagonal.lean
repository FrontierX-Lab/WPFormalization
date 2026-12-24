import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedParameterCartesianMap
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedParameterClosedConditions

/-! Restricting the list of original ordered marks and recovering the remaining
equations on the shorter family's diagonal over arbitrary base schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {g n m : ℕ} (i : Fin n ↪ Fin m)
    (F G : StableMarkedCurveFamily S g m)

/-- Keep the ordered marks specified by the injection, on exactly the same curve. -/
def actualPrestableSelectedMarks : PointedPrestableFamily S g n where
  curve := F.prestable.curve
  projection := F.prestable.projection
  proper := F.prestable.proper
  flat := F.prestable.flat
  lfp := F.prestable.lfp
  connected := F.prestable.connected
  reduced := F.prestable.reduced
  geometricFibres := F.prestable.geometricFibres
  marks j := F.prestable.marks (i j)
  section_eq j := F.prestable.section_eq (i j)
  disjoint := fun _ _ h => F.prestable.disjoint (fun he => h (i.injective he))
  smoothMarks j := F.prestable.smoothMarks (i j)

variable (hF : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks i F))
    (hG : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks i G))

/-- The shorter original stable family when forgetting requires no contraction. -/
def actualStableSelectedMarks (h : HasFiniteGeometricAutomorphisms
    (actualPrestableSelectedMarks i F)) : StableMarkedCurveFamily S g n :=
  ⟨actualPrestableSelectedMarks i F, h⟩

local notation "A" => actualStableSelectedMarks i F hF
local notation "B" => actualStableSelectedMarks i G hG
local notation "H" => actualStableMarkedIsomorphismFppfSheaf F G
local notation "K" => actualStableMarkedIsomorphismFppfSheaf A B
local notation "p" => F.prestable.projection
local notation "q" => G.prestable.projection

open MarkedParameter

/-- Forgetting marks is injective on isomorphisms after arbitrary base changes. -/
def actualSelectedMarksHom (T : Over S) : (H).obj.obj (op T) ↪ (K).obj.obj (op T) where
  toFun x := by
    let a : cartesianStableFamily F T.hom ⟶ cartesianStableFamily G T.hom := x
    exact ⟨a.iso, a.hom_over, fun j => a.marks (i j)⟩
  inj' := by
    intro x y h
    apply MarkedParameter.ext F G (T := T)
    exact congrArg (fun z => total A B (T := T) z ≫ pullback.fst q T.hom) h

variable {Y : Over S}

private theorem selectedProjection (E : (K).obj.RepresentableBy Y) {T : Over S} (f : T ⟶ Y) :
    total A B (T := T) (E.homEquiv f) ≫ pullback.fst q T.hom =
      restriction p f ≫ total A B (T := Y) (E.homEquiv (𝟙 Y)) ≫ pullback.fst q Y.hom := by
  have ht : (K).obj.map f.op (E.homEquiv (𝟙 Y)) = E.homEquiv f := by
    rw [← E.homEquiv_comp, Category.comp_id]
  rw [← ht]
  exact stableMarkedPullHomRestriction_fst A B Y.hom Y.hom (E.homEquiv (𝟙 Y))
    f.left T.hom T.hom (Over.w f) (Over.w f)

set_option maxHeartbeats 1000000 in
-- Compare the two genuine isomorphism sheaves on all scheme tests.
/-- The longer diagonal is cut out inside the shorter one by closed mark equations.
The inclusion on arbitrary scheme points forgets precisely the omitted marks. -/
theorem exists_actualStableSelectedMarksDiagonal (e : (K).obj.RepresentableBy Y) :
    ∃ (Z : Over S) (j : Z ⟶ Y) (E' : (H).obj.RepresentableBy Z), IsClosedImmersion j.left ∧
      ∀ (T : Over S) (f : T ⟶ Z),
        actualSelectedMarksHom i F G hF hG T (E'.homEquiv f) = e.homEquiv (f ≫ j) := by
  let : IsProper q := G.prestable.proper
  let : IsSeparated (Over.mk q).hom := inferInstanceAs (IsSeparated q)
  let a : cartesianStableFamily A Y.hom ⟶ cartesianStableFamily B Y.hom := e.homEquiv (𝟙 Y)
  obtain ⟨Z, j, hj, h⟩ := exists_actualMarkedParameterClosedConditions
    (image F G (P := Y) a.iso a.hom_over) (target G Y)
  let : Mono j := Over.mono_of_mono_left j
  obtain ⟨u, hu⟩ := exists_markedRestriction F G a.iso a.hom_over j
    ((h Z j).mp ⟨𝟙 Z, Category.id_comp _⟩)
  have read (T : Over S) (f : T ⟶ Z) :
      actualSelectedMarksHom i F G hF hG T ((H).obj.map f.op u) = e.homEquiv (f ≫ j) := by
    apply MarkedParameter.ext A B (T := T)
    exact (restriction_on_tests F G a.iso j f u hu).trans
      (selectedProjection i F G hF hG e (f ≫ j)).symm
  have bij (T : Over S) : Function.Bijective (fun f : T ⟶ Z => (H).obj.map f.op u) := by
    constructor
    · intro f k he
      apply (cancel_mono j).mp
      apply e.homEquiv.injective
      rw [← read, ← read]
      exact congrArg (actualSelectedMarksHom i F G hF hG T) he
    · intro x
      let f : T ⟶ Y := e.homEquiv.symm (actualSelectedMarksHom i F G hF hG T x)
      have hf : e.homEquiv f = actualSelectedMarksHom i F G hF hG T x :=
        e.homEquiv.apply_symm_apply _
      let b : cartesianStableFamily F T.hom ⟶ cartesianStableFamily G T.hom := x
      have hp := selectedProjection i F G hF hG e f
      rw [hf] at hp
      obtain ⟨k, hk⟩ := (h T f).mpr ((marks_iff F G a.iso a.hom_over f
        b.iso.hom b.hom_over hp).mpr b.marks)
      refine ⟨k, (actualSelectedMarksHom i F G hF hG T).injective ?_⟩
      exact (read T k).trans ((congrArg e.homEquiv hk).trans hf)
  refine ⟨Z, j, { homEquiv := Equiv.ofBijective _ (bij _), homEquiv_comp := ?_ }, hj, read⟩
  intro T W f k
  change (H).obj.map (f ≫ k).op u = (H).obj.map f.op ((H).obj.map k.op u)
  rw [op_comp, CategoryTheory.Functor.map_comp_apply]

/-- Finite proper unramified diagonals pass from any stable ordered sublist of marks
to the full list on the same original curves. -/
theorem exists_actualStableFiniteDiagonal_of_selectedMarks (e : (K).obj.RepresentableBy Y)
    [IsFinite Y.hom] [FormallyUnramified Y.hom] :
    ∃ Z : Over S, Nonempty ((H).obj.RepresentableBy Z) ∧ IsProper Z.hom ∧ IsFinite Z.hom ∧
      FormallyUnramified Z.hom := by
  obtain ⟨Z, j, E', hj, _⟩ := exists_actualStableSelectedMarksDiagonal i F G hF hG e
  refine ⟨Z, ⟨E'⟩, ?_⟩
  rw [← Over.w j]
  let : Mono j.left := inferInstance
  let : FormallyUnramified j.left := inferInstance
  exact ⟨inferInstance, inferInstance, MorphismProperty.comp_mem @FormallyUnramified
    _ _ inferInstance inferInstance⟩

end WP.AlgebraicGeometry.MarkedCurves
