import Papers.WP.Proof.AlgebraicGeometry.ActualValuationForgetInduction
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedSeparatingExtension

/-! Repeated contractions preserving a stable generic unmarked curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open SepTree.Cutting

local notation:max "pt " R:max => Spec (CommRingCat.of R)


variable {S : Scheme.{0}} {g m n : ℕ}

theorem retained_of_cartesian {K : Type} [Field K] [IsAlgClosed K] (y : pt K ⟶ S)
    (A : PointedPrestableFamily S g (m + 1)) (F : StableMarkedCurveFamily (pt K) g 0)
    {u : F.prestable.curve ⟶ A.curve}
    (h : IsPullback u F.prestable.projection A.projection y) : Retained y A := by
  let I := (cartesianStableFamilyIdentity.app F).hom
  let B := (cartesianStableFamilyFunctor (𝟙 _)).obj F
  let _ : Finite (MarkedFamilyIso B.prestable.projection B.prestable.projection
      B.prestable.marks B.prestable.marks) := F.stable K (𝟙 _)
  let _ : Finite (MarkedFamilyIso F.prestable.projection F.prestable.projection
      F.prestable.marks F.prestable.marks) :=
    Finite.of_injective I.automorphismEquiv.symm I.automorphismEquiv.symm.injective
  let q := pullback.snd A.projection y
  let e : MarkedFamilyIso F.prestable.projection q F.prestable.marks Fin.elim0 :=
    ⟨h.isoPullback,h.isoPullback_hom_snd,fun t => Fin.elim0 t⟩
  let _ : Finite (Aut q) := Finite.of_injective
    e.automorphismEquiv.symm e.automorphismEquiv.symm.injective
  let a := fun t : Fin m => fibreMarks A y t.succ
  let f : MarkedFamilyIso q q a a → Aut q :=
    fun v => ⟨v.iso,v.hom_over,fun t => Fin.elim0 t⟩
  exact Finite.of_injective f fun _ _ h =>
    MarkedFamilyIso.ext_iso (congrArg (fun f : Aut q => f.iso) h)

theorem after {X Y Z U : Scheme.{0}} {p : X ⟶ U} {q : Y ⟶ S} {r : Z ⟶ S}
    {u : X ⟶ Y} {y : U ⟶ S} {c : Y ⟶ Z}
    (h : IsPullback u p q y) (hc : c ≫ r = q) (he : IsIso (fibreMap y c hc)) :
    IsPullback (u ≫ c) p r y := by
  let a := h.isoPullback.hom ≫ fibreMap y c hc
  have ha : a ≫ pullback.snd r y = p := by
    unfold a
    rw [Category.assoc,fibreMap_snd,h.isoPullback_hom_snd]
  have hp : IsPullback a p (pullback.snd r y) (𝟙 U) :=
    IsPullback.of_horiz_isIso ⟨ha.trans (Category.comp_id _).symm⟩
  have h' := hp.paste_horiz (IsPullback.of_hasPullback r y)
  unfold a at h'
  rw [Category.assoc,fibreMap_fst,← Category.assoc,h.isoPullback_hom_fst,
    Category.id_comp] at h'
  exact h'


variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Algebra ℂ V]
    (K : Type) [Field K] [Algebra V K] [IsFractionRing V K] [IsAlgClosed K]

local notation "η" => Spec.algebraMap V K

theorem strip (h : 2 < 2 * g) (F : StableMarkedCurveFamily (pt K) g 0)
    (A : StableMarkedCurveFamily (pt V) g n) (u : F.prestable.curve ⟶ A.prestable.curve)
    (hu : IsPullback u F.prestable.projection A.prestable.projection (η)) :
    ∃ (D : StableMarkedCurveFamily (pt V) g 0) (c : A.prestable.curve ⟶ D.prestable.curve),
      Surjective c ∧ c ≫ D.prestable.projection = A.prestable.projection ∧
      IsPullback (u ≫ c) F.prestable.projection D.prestable.projection (η) := by
  induction n with
  | zero => exact ⟨A,𝟙 _,inferInstance,Category.id_comp _,by rw [Category.comp_id]; exact hu⟩
  | succ m ih =>
    obtain ⟨B,c,hc,_,_,hi,_⟩ := step K h A
    have he := hi (retained_of_cartesian (η) A.prestable F hu)
    obtain ⟨D,d,_,hd,hg⟩ := ih B (u ≫ c) (after hu hc he)
    exact ⟨D,c ≫ d,inferInstance,by rw [Category.assoc,hd,hc],by rw [← Category.assoc]; exact hg⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
