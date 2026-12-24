import Papers.WP.Proof.AlgebraicGeometry.ActualComplexEtaleComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualSimultaneousMarkedFrames

/-! At each actual complex point of a smooth chart, take étale coordinates
on an affine open with simultaneous frames for all the marked lines. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open WP.Geometry.SectionConormal WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {S : Scheme.{0}} {d g n : ℕ}

theorem lift_affine_open {s : Point S} {U : S.Opens} (hU : IsAffineOpen U)
    (hx : s (IsLocalRing.closedPoint ℂ) ∈ U) :
    ∃ z : Point (Spec Γ(S, U)), z ≫ hU.fromSpec = s := by
  have h : Set.range s ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨t, rfl⟩
    rw [Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
    exact hx
  exact ⟨_, IsOpenImmersion.lift_fac _ _ h⟩

theorem smooth_coordinate (p : S ⟶ ground) [SmoothOfRelativeDimension d p] (s : Point S) :
    ∃ (B : Scheme.{0}) (_ : IsAffine B) (j : B ⟶ S) (_ : IsOpenImmersion j)
      (π : B ⟶ Space d) (_ : Etale π) (v : Point B),
      v ≫ j = s ∧ π ≫ scalar d = j ≫ p := by
  let x := s (IsLocalRing.closedPoint ℂ)
  obtain ⟨U, _, V, hV, hx, hle, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := p) x
  have hU : U = ⊤ := by
    apply top_unique
    intro u _
    rw [Subsingleton.elim u (p x)]
    exact hle hx
  subst U
  let R := CommRingCat.of ℂ
  let t := (p.appLE (⊤ : (Spec R).Opens) V hle).hom
  let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm
  have hStd : (t.comp e.toRingHom).IsStandardSmoothOfRelativeDimension d :=
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d)).right t e hs
  obtain ⟨a, h, ha⟩ := hStd.exists_etale_mvPolynomial
  let π : Spec Γ(S, V) ⟶ Space d := Spec.map (CommRingCat.ofHom a)
  have hπ : Etale π := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr ha
  obtain ⟨v, hv⟩ := lift_affine_open (s := s) hV hx
  refine ⟨_, inferInstance, hV.fromSpec, inferInstance, π, hπ, v, hv, ?_⟩
  let H := isAffineOpen_top (Spec R)
  have HT : H.fromSpec = Spec.map (Scheme.ΓSpecIso R).inv := by
    apply (cancel_mono (Spec R).toSpecΓ).mp
    rw [H.fromSpec_toSpecΓ, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
    simp
  unfold π scalar
  rw [← H.SpecMap_appLE_fromSpec p hV hle, HT, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext h)

structure FramedChart (p : S ⟶ ground) (F : StableMarkedCurveFamily S g n)
    (d : ℕ) (s : Point S) where
  B : Scheme.{0}
  affine : IsAffine B
  j : B ⟶ S
  immersion : IsOpenImmersion j
  coordinates : LocalChart (j ≫ p) d
  x : Model d
  mem : x ∈ coordinates.domain
  center : coordinates.point x ≫ j = s
  frames : ∀ i, unit B ≅ markedCotangent (cartesianStableFamily F j) i

theorem exists_framed_chart (p : S ⟶ ground) [SmoothOfRelativeDimension d p]
    (F : StableMarkedCurveFamily S g n) {s : Point S} (hs : s ≫ p = 𝟙 _) :
    Nonempty (FramedChart p F d s) := by
  obtain ⟨U, hU, hx, ⟨u⟩⟩ := exists_simultaneous_marked_frames F (s (IsLocalRing.closedPoint ℂ))
  obtain ⟨v, hv⟩ := lift_affine_open (s := s) hU hx
  let _ : SmoothOfRelativeDimension d (hU.fromSpec ≫ p) :=
    HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension d)
      hU.fromSpec p inferInstance
  obtain ⟨B, hB, k, hk, π, hπ, w, hw, he⟩ :=
    smooth_coordinate (d := d) (hU.fromSpec ≫ p) v
  have hs' : w ≫ (k ≫ hU.fromSpec) ≫ p = 𝟙 _ := by
    rw [← Category.assoc, ← Category.assoc, hw, hv, hs]
  obtain ⟨C, _, hC, hC'⟩ := LocalChart.exists_at
    (he.trans (Category.assoc k hU.fromSpec p).symm) hs'
  refine ⟨⟨B, hB, k ≫ hU.fromSpec, inferInstance, C, C.read w, hC,
    by rw [hC', ← Category.assoc, hw, hv], ?_⟩⟩
  intro i
  let _ := stableMarkedCotangent_baseChangeMap_isIso F hU.fromSpec i
  let _ := stableMarkedCotangent_baseChangeMap_isIso F (k ≫ hU.fromSpec) i
  exact framePullback k (u i ≪≫ (asIso
    (stableMarkedCotangent_baseChangeMap F hU.fromSpec i)).symm) ≪≫
    (Scheme.Modules.pullbackComp k hU.fromSpec).app (markedCotangent F i) ≪≫
    asIso (stableMarkedCotangent_baseChangeMap F (k ≫ hU.fromSpec) i)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
