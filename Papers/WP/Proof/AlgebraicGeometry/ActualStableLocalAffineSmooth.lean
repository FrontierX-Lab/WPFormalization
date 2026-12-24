import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalModuleFrameScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLocalAffineLift

/-! Étale coordinates and their local lifts over the polynomial line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice.AffineLift

open WP.Geometry.Prestable WP.AlgebraicGeometry.UniversalSmoothing

open NodeSectionExpansion

variable {A R B C : Type} [CommRing A] [CommRing R] [CommRing B] [CommRing C]
    {X Y S T : Scheme.{0}}

open MvPolynomial WP.AlgebraicGeometry.CurveGenus

private abbrev line (A : Type) [CommRing A] :=
  CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin 1) A)

theorem line_change (l : A →+* R) :
    IsPullback (sp (MvPolynomial.map (σ := Fin 1) l)) (Spec.map (line R)) (Spec.map (line A))
      (sp l) := by
  let m := CommRingCat.ofHom (MvPolynomial.map (σ := Fin 1) l)
  apply isPullback_SpecMap_of_isPushout (line A) (CommRingCat.ofHom l) m (line R)
  have h : line A ≫ m = CommRingCat.ofHom l ≫ line R :=
    CommRingCat.hom_ext (RingHom.ext (map_C l))
  let d (s : PushoutCocone (line A) (CommRingCat.ofHom l)) :=
    CommRingCat.ofHom (eval₂Hom s.inr.hom (fun i : Fin 1 => s.inl (MvPolynomial.X i)))
  refine ⟨⟨h⟩, ⟨PushoutCocone.IsColimit.mk h d ?_ ?_ ?_⟩⟩
  · intro s
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      change eval₂Hom s.inr.hom _ (MvPolynomial.map l (MvPolynomial.C a)) = _
      rw [map_C, eval₂Hom_C]
      exact (ConcreteCategory.congr_hom s.condition a).symm
    intro i
    change eval₂Hom s.inr.hom _ (MvPolynomial.map l (MvPolynomial.X i)) = _
    rw [map_X, eval₂Hom_X']
  · intro s
    exact CommRingCat.hom_ext (RingHom.ext (fun r => eval₂Hom_C _ _ _))
  intro s f hl hr
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    exact (ConcreteCategory.congr_hom hr a).trans (eval₂Hom_C _ _ _).symm
  intro i
  have e := ConcreteCategory.congr_hom hl (MvPolynomial.X i)
  change f (MvPolynomial.map l (MvPolynomial.X i)) = _ at e
  rw [map_X] at e
  exact e.trans (eval₂Hom_X' s.inr.hom (fun j : Fin 1 => s.inl (MvPolynomial.X j)) i).symm

theorem smooth_chart [Subsingleton (Spec (CommRingCat.of R))]
    {u : A →+* R} (hu : Function.Surjective u)
    (q : X ⟶ Spec (CommRingCat.of R)) [SmoothOfRelativeDimension 1 q] (x : X) :
    At (sp u) q x := by
  obtain ⟨U, _, V, hV, hx, hVU, hStd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := q) x
  have hU : U = ⊤ := top_unique fun y _ => (Subsingleton.elim (q x) y) ▸ hVU hx
  subst U
  have hStd' : (affineGroundConstants q V).hom.IsStandardSmoothOfRelativeDimension 1 := by
    let e := (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.symm
    change ((q.appLE ⊤ V hVU).hom.comp e.toRingHom).IsStandardSmoothOfRelativeDimension 1
    exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1)).2 _ _ hStd
  obtain ⟨g, hg, he⟩ := hStd'.exists_etale_mvPolynomial
  have hv : hV.fromSpec ≫ q = sp g ≫ Spec.map (line R) := by
    change _ = sp g ≫ sp MvPolynomial.C
    rw [← sp_comp, hg]
    change _ = Spec.map (affineGroundConstants q V)
    rw [← ActualRelativeCanonicalModuleFrame.specPreimage_affineGroundConstants hV,
      Spec.map_preimage]
  obtain ⟨z, hz⟩ := (show x ∈ Set.range hV.fromSpec by rw [hV.range_fromSpec]; exact hx)
  apply covers hV.fromSpec z hz
  rw [hv]
  let : Etale (sp g) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr he
  let : Flat (Spec.map (line A)) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  exact over_spec (MvPolynomial.map_surjective u hu) (line_change u) (sp g) z

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice.AffineLift
