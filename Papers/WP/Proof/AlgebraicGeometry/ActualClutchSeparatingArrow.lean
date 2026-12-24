import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingTransition

/-! The marked comparison arrow induced by two comparisons over one test scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating

open Contract
variable {S T U : Scheme.{0}} {g h m n : ℕ}
    {A : StableMarkedCurveFamily S g (m + 1)} {B : StableMarkedCurveFamily S h (n + 1)}
    {C : StableMarkedCurveFamily T g (m + 1)} {D : StableMarkedCurveFamily T h (n + 1)}

open ComplexEtale WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.Geometry.SectionConormal.BaseChange

namespace Cartesian

variable {X : StableMarkedCurveFamily S g n} {Y : StableMarkedCurveFamily T g n}
    {Z : StableMarkedCurveFamily U g n} {f : S ⟶ T} {q : S ⟶ U}

def ofIso (e : X ⟶ cartesianStableFamily Y f) : Cartesian f X Y :=
  ⟨_,(FreshMark.ofMarkedIso e).1,(FreshMark.ofMarkedIso e).2⟩

theorem compare_ofIso (e : X ⟶ cartesianStableFamily Y f) : (ofIso e).compare = e := by
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply pullback.hom_ext
  · exact (ofIso e).square.isoPullback_hom_fst
  exact (ofIso e).square.isoPullback_hom_snd.trans e.hom_over.symm

theorem compare_injective :
    Function.Injective (compare (f := f) (X := X) (Y := Y)) := by
  intro u v h
  apply Cartesian.ext
  have he := congrArg (fun a : X ⟶ cartesianStableFamily Y f =>
    a.iso.hom ≫ pullback.fst Y.prestable.projection f) h
  exact u.square.isoPullback_hom_fst.symm.trans (he.trans v.square.isoPullback_hom_fst)

theorem compare_pull : (pull Y f).compare = 𝟙 _ := by
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply pullback.hom_ext
  · exact (pull Y f).square.isoPullback_hom_fst.trans (Category.id_comp _).symm
  exact (pull Y f).square.isoPullback_hom_snd.trans (Category.id_comp _).symm

theorem across_pull (e : cartesianStableFamily Y f ⟶ cartesianStableFamily Z q) :
    (pull Y f).across (ofIso e) = e := by
  rw [across,compare_pull,compare_ofIso]
  exact Category.id_comp e

end Cartesian

variable {E : StableMarkedCurveFamily U g (m + 1)} {F : StableMarkedCurveFamily U h (n + 1)}
    (K : Join C D) (L : Join E F) {f : S ⟶ T} {q : S ⟶ U}
    [IsAffine S] [IsReduced S] [IsLocallyNoetherian S]

def arrow (e : cartesianStableFamily C f ⟶ cartesianStableFamily E q)
    (a : cartesianStableFamily D f ⟶ cartesianStableFamily F q) :
    cartesianStableFamily K.family f ⟶ cartesianStableFamily L.family q :=
  let J := join (cartesianStableFamily C f) (cartesianStableFamily D f)
  (J.map K (.pull C f) (.pull D f)).across (J.map L (.ofIso e) (.ofIso a))

theorem arrow_injective {e e' : cartesianStableFamily C f ⟶ cartesianStableFamily E q}
    {a a' : cartesianStableFamily D f ⟶ cartesianStableFamily F q}
    (ha : arrow K L e a = arrow K L e' a') : e = e' ∧ a = a' := by
  unfold arrow Cartesian.across at ha
  dsimp only at ha
  have hf := Cartesian.compare_injective ((cancel_epi _).mp ha)
  obtain ⟨h₁,h₂⟩ := Join.faithful _ _ _ _ hf
  rw [← Cartesian.compare_ofIso e,← Cartesian.compare_ofIso a,h₁,h₂,
    Cartesian.compare_ofIso,Cartesian.compare_ofIso]
  exact ⟨rfl,rfl⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
