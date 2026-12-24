import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjPreimage
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! A cover by some affine positive section opens suffices for relative
Proj reconstruction of a proper original scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousLocalization

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] {X : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "A" => actualZariskiLineSectionRing O u
local notation "G" => actualZariskiLineSectionRing_grade O u
local notation "Grade" => actualZariskiLinePowerSections O u

private abbrev coeff {d : ℕ} (s : Grade d) : A :=
  actualZariskiLineSectionRing_gradeInclusion O u d s
private theorem coeff_mem {d : ℕ} (s : Grade d) : coeff O u s ∈ G d := ⟨s,rfl⟩
private abbrev W {d : ℕ} (s : Grade d) := actualZariskiLinePowerSections_nonvanishing O u s
private abbrev D {d : ℕ} (s : Grade d) := Proj.basicOpen G (coeff O u s)
private abbrev C (i : ι) := (⊤ : X.Opens) ⊓ O i
private abbrev J (i j : ι) := (⊤ : X.Opens) ⊓ (O i ⊓ O j)

/-- Positive homogeneous sections refine arbitrary open neighborhoods in the section Proj. -/
theorem actualZariskiLineSectionProj_positive_basis {y : Proj G} {V : (Proj G).Opens} (hy : y ∈ V) :
    ∃ (d : ℕ) (_ : 0 < d) (s : Grade d), y ∈ D O u s ∧ D O u s ≤ V := by
  obtain ⟨_, ⟨a, rfl⟩, ha, haV⟩ :=
    Opens.isBasis_iff_nbhd.mp (Proj.isBasis_basicOpen G) hy
  have ha' : y ∈ ⨆ i, Proj.basicOpen G (GradedRing.proj G i a) :=
    Proj.basicOpen_eq_iSup_proj G a ▸ ha
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ha'
  let U := Proj.affineOpenCover G
  let j : Σ m : PNat, G m := U.idx y
  have hj := U.covers y
  change y ∈ (Proj.awayι G j.2.val j.2.2 j.1.2).opensRange at hj
  rw [Proj.opensRange_awayι] at hj
  let r := DirectSum.decompose G a i
  let b : G (i + j.1) := ⟨r.val * j.2.val, SetLike.mul_mem_graded r.2 j.2.2⟩
  let s := (actualZariskiLineSectionRing_gradeEquiv O u _).symm b
  have hCoeff : coeff O u s = r.val * j.2.val :=
    congrArg Subtype.val ((actualZariskiLineSectionRing_gradeEquiv O u _).apply_symm_apply b)
  have hD : D O u s = Proj.basicOpen G r.val ⊓ Proj.basicOpen G j.2.val := by
    change Proj.basicOpen G (coeff O u s) = _
    rw [hCoeff, Proj.basicOpen_mul]
  refine ⟨i + j.1, Nat.add_pos_right _ j.1.2, s, hD.symm ▸ ⟨hi,hj⟩, ?_⟩
  rw [hD]
  exact inf_le_left.trans ((le_iSup (fun k => Proj.basicOpen G (GradedRing.proj G k a)) i).trans
    ((Proj.basicOpen_eq_iSup_proj G a).symm.le.trans haV))

variable [Finite ι]
  (hAffine : ∀ i, IsAffineOpen (C O i)) (hOverlap : ∀ i j, IsAffineOpen (J O i j))
  (hu : ∀ i j, IsUnit (u i j))

include hAffine hOverlap hu in
/-- A nonempty positive standard open of the original section Proj
comes from a section with a nonempty original nonvanishing open. -/
theorem actualZariskiLineSectionProj_nonvanishingNonempty {d : ℕ} (s : Grade d) (hd : 0 < d)
    (h : (D O u s : Set (Proj G)).Nonempty) : (W O u s : Set X).Nonempty := by
  obtain ⟨y,hy⟩ := h
  let e := Proj.basicOpenIsoSpec G (coeff O u s) (coeff_mem O u s) hd
  let z : PrimeSpectrum (Away G (coeff O u s)) := e.hom ⟨y,hy⟩
  let E := actualZariskiLineSectionProj_globalEvalIso O u s hAffine hOverlap hu
  by_contra! hW
  have hs : W O u s = ⊥ := Opens.ext hW
  let : Subsingleton (Γ(X, W O u s) : Type) :=
    CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty hs)
  have hS : Subsingleton (Away G (coeff O u s)) := E.injective.subsingleton
  exact (PrimeSpectrum.isEmpty_iff_subsingleton.mpr hS).false z

omit [Finite ι] in
private theorem basicCover (h : ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : Grade d),
    IsAffineOpen (W O u s) ∧ x ∈ W O u s) :
    actualZariskiLineSectionProj_hasPositiveCover O u := by
  intro x
  obtain ⟨d,hd,s,_,hx⟩ := h x
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨d,hd,s,i,hi⟩

private abbrev comparison (h : ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : Grade d),
    IsAffineOpen (W O u s) ∧ x ∈ W O u s) :=
  actualZariskiLineSectionProj_comparison O u hu (basicCover O u h)

include hAffine hOverlap in
private theorem comparison_openImmersion (h : ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : Grade d),
    IsAffineOpen (W O u s) ∧ x ∈ W O u s) : IsOpenImmersion (comparison O u hu h) := by
  let f := comparison O u hu h
  have localMap {d : ℕ} (s : Grade d) (hd : 0 < d) (hW : IsAffineOpen (W O u s)) :
      IsOpenImmersion ((W O u s).ι ≫ f) := by
    rw [show f = actualZariskiLineSectionProj_comparison O u hu (basicCover O u h) from rfl,
      actualZariskiLineSectionProj_comparison_nonvanishing O u s hd hu (basicCover O u h),
      actualZariskiLineSectionProj_nonvanishingMap_eq_affineIso O u s hd hAffine hOverlap hu hW]
    infer_instance
  apply IsOpenImmersion.of_forall_source_exists f
  · intro x x' hh
    obtain ⟨d,hd,s,hW,hx⟩ := h x
    have hw := actualZariskiLineSectionProj_comparison_preimage O u s hd hu (basicCover O u h)
    change f ⁻¹ᵁ D O u s = W O u s at hw
    have hx₀ : f x ∈ D O u s := show x ∈ f ⁻¹ᵁ D O u s from hw.symm ▸ hx
    have hx'₀ : f x' ∈ D O u s := hh ▸ hx₀
    have hx' : x' ∈ W O u s := hw ▸ (show x' ∈ f ⁻¹ᵁ D O u s from hx'₀)
    let := localMap s hd hW
    have he : (⟨x,hx⟩ : (W O u s).toScheme) = ⟨x',hx'⟩ :=
      ((W O u s).ι ≫ f).isOpenEmbedding.injective hh
    exact congrArg (W O u s).ι he
  · intro x
    obtain ⟨d,hd,s,hW,hx⟩ := h x
    exact ⟨(W O u s).toScheme, (W O u s).ι, inferInstance,
      ⟨⟨x,hx⟩,rfl⟩, localMap s hd hW⟩

include hAffine hOverlap in
/-- The comparison to Proj identifies a proper original scheme as soon as
some affine nonvanishing opens of positive sections cover that scheme. -/
theorem actualZariskiLineSectionProj_isIso_of_affinePositiveSubcover
    (q : X ⟶ Spec (CommRingCat.of R)) [IsProper q]
    (h : ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : Grade d),
      IsAffineOpen (W O u s) ∧ x ∈ W O u s) : IsIso (comparison O u hu h) := by
  let f := comparison O u hu h
  let p := gradedProjToCoefficients G ≫ Spec.map (CurveGenus.affineGroundConstantsTop q)
  have hproj : f ≫ p = q := by
    change f ≫ gradedProjToCoefficients G ≫
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ q.appTop) = _
    rw [← Category.assoc, actualZariskiLineSectionProj_comparison_over O u hu (basicCover O u h),
      Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  let : IsProper (f ≫ p) := hproj.symm ▸ ‹IsProper q›
  let : IsSeparated p := by unfold p gradedProjToCoefficients; infer_instance
  let : IsProper f := IsProper.of_comp f p
  have hDense : Dense (Set.range f) := by
    apply dense_iff_inter_open.mpr
    intro V hV hV'
    obtain ⟨y,hy⟩ := hV'
    obtain ⟨d,hd,s,hs,hle⟩ := actualZariskiLineSectionProj_positive_basis O u
      (V := ⟨V,hV⟩) hy
    obtain ⟨x,hx⟩ := actualZariskiLineSectionProj_nonvanishingNonempty O u hAffine hOverlap hu s hd
      ⟨y,hs⟩
    have hw := actualZariskiLineSectionProj_comparison_preimage O u s hd hu (basicCover O u h)
    change f ⁻¹ᵁ D O u s = W O u s at hw
    have hx₀ : f x ∈ D O u s := show x ∈ f ⁻¹ᵁ D O u s from hw.symm ▸ hx
    exact ⟨f x, hle hx₀, x, rfl⟩
  have hClosed : IsClosed (Set.range f) := f.isClosedMap.isClosed_range
  exact (isIso_iff_isOpenImmersion_and_surjective f).mpr
    ⟨comparison_openImmersion O u hAffine hOverlap hu h,
      ⟨fun y => by
        have hr : y ∈ Set.range f := by simpa only [hClosed.closure_eq] using hDense y
        obtain ⟨x,hx⟩ := hr
        exact ⟨x,hx⟩⟩⟩

include hAffine hOverlap hu in
/-- Once the affine positive subcover reconstructs the original scheme,
every positive section has an affine original nonvanishing open. -/
theorem actualZariskiLineSectionProj_isAffineOpen_nonvanishing_of_affinePositiveSubcover
    (q : X ⟶ Spec (CommRingCat.of R)) [IsProper q]
    (h : ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : Grade d),
      IsAffineOpen (W O u s) ∧ x ∈ W O u s) {d : ℕ} (s : Grade d) (hd : 0 < d) :
    IsAffineOpen (W O u s) := by
  let f := comparison O u hu h
  let : IsIso f := actualZariskiLineSectionProj_isIso_of_affinePositiveSubcover O u
    hAffine hOverlap hu q h
  change IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O u s)
  rw [← actualZariskiLineSectionProj_comparison_preimage O u s hd hu (basicCover O u h)]
  exact (Proj.isAffineOpen_basicOpen G (coeff O u s) (coeff_mem O u s) hd).preimage f

end WP.AlgebraicGeometry
