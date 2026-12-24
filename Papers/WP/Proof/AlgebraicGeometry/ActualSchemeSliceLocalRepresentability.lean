import Papers.WP.Proof.AlgebraicGeometry.ActualSliceTotalSheaf
import Papers.WP.Proof.AlgebraicGeometry.ActualSliceRepresentativePullback
import Mathlib.AlgebraicGeometry.Sites.Representability

/-! Representability of a genuine scheme-slice Zariski sheaf from original open charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace WP.AlgebraicGeometry

variable {S : Scheme.{u}} (F : Sheaf (Scheme.zariskiTopology.over S) (Type u))
  (U : S.OpenCover.{u}) (X : ∀ i : U.I₀, Over (U.X i))
  (e : ∀ i, yoneda.obj (X i) ≅ (Over.map (U.f i)).op ⋙ F.obj)

private abbrev D := (actualSliceOverYonedaEquiv S).inverse.obj F.obj
private abbrev s (i : U.I₀) := actualSliceLocalRepresentativeMap (U.f i) F.obj (X i) (e i)

/-- The original representative of a slice chart maps by a representable open immersion to the
original total functor. Its genuine base change is the pullback of the original base open. -/
theorem actualSchemeSliceLocalRepresentative_isOpen (i : U.I₀) :
    IsOpenImmersion.presheaf (s F U X e i) := by
  apply MorphismProperty.relative.of_exists
  intro T b
  let t := yonedaEquiv b
  let q : T ⟶ S := (D F).hom.app (op T) t
  let B : Over S := Over.mk q
  obtain ⟨a, ha⟩ := exists_actualSliceLocalRepresentative_isPullback
    (U.f i) F.obj (X i) B (e i) t rfl
  refine ⟨pullback q (U.f i), yoneda.map a, pullback.fst q (U.f i), ?_, ?_⟩
  · have hb : yonedaEquiv.symm t = b := yonedaEquiv.symm_apply_apply b
    rw [← hb]
    exact ha
  · have : IsOpenImmersion (U.f i) := U.map_prop i
    infer_instance

/-- The local representatives jointly cover the original total sheaf, because any original
point restricts to the actual pullback of the base cover. -/
theorem actualSchemeSliceLocalRepresentatives_locallySurjective :
    Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc (s F U X e)) where
  imageSieve_mem {T} t := by
    let q : T ⟶ S := (D F).hom.app (op T) t
    let B : Over S := Over.mk q
    let V : T.OpenCover.{u} := U.pullback₁ q
    refine Scheme.zariskiTopology.superset_covering ?_ V.mem_grothendieckTopology
    intro W f hf
    obtain ⟨i, g, rfl⟩ := Sieve.ofArrows.exists hf
    suffices h : Presheaf.imageSieve (Sigma.desc (s F U X e)) t (V.f i) from
      (Presheaf.imageSieve _ _).downward_closed h g
    obtain ⟨a, _, ha⟩ := exists_actualSliceLocalRepresentativePullbackArrow
      (U.f i) F.obj (X i) (e i) B t rfl
    refine ⟨(Sigma.ι (fun j => yoneda.obj (X j).left) i).app _ a, ?_⟩
    simpa only [← NatTrans.comp_app_apply, Sigma.ι_comp_desc] using! ha

include e in
/-- The actual representing scheme is obtained from genuine open representatives. Seen on the
slice its structure morphism is the original base map. -/
theorem actualSchemeSlice_representable_of_localRepresentatives : F.obj.IsRepresentable := by
  let Y : Sheaf Scheme.zariskiTopology (Type u) :=
    ⟨(D F).left, actualSliceOverYonedaTotal_isSheaf Scheme.zariskiTopology S F⟩
  let : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc (s F U X e)) :=
    actualSchemeSliceLocalRepresentatives_locallySurjective F U X e
  apply actualSliceRepresentable_of_totalRepresentable S F.obj
  exact Scheme.LocalRepresentability.isRepresentable (F := Y) (f := s F U X e)
    (fun i => actualSchemeSliceLocalRepresentative_isOpen F U X e i)

end WP.AlgebraicGeometry
