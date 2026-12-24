import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableSectionCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothLineMarkedIdeal
import Papers.WP.Proof.Geometry.Node.OriginalMarkedIdealSheaf

/-! The actual prestable section has a regular-principal defining ideal
in its original affine charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog

/-- An actual affine chart of the original prestable section on which its
defining Cartier ideal is the kernel of the original augmentation. -/
structure MarkedCartierChart {S : Scheme.{0}} {g n : ℕ}
    (F : PointedPrestableFamily S g n) (k : Fin n) (x : S) where
  V : S.Opens
  affine : IsAffineOpen V
  point : x ∈ V
  ring : CommRingCat.{0}
  ground : Γ(S, V) ⟶ ring
  sectionRing : ring ⟶ Γ(S, V)
  sectionRing_ground : ground ≫ sectionRing = 𝟙 _
  intoCurve : Spec ring ⟶ F.curve
  [open_intoCurve : IsOpenImmersion intoCurve]
  intoCurve_ground : intoCurve ≫ F.projection = Spec.map ground ≫ affine.fromSpec
  intoCurve_mark : Spec.map sectionRing ≫ intoCurve = affine.fromSpec ≫ F.marks k
  section_cartesian :
    IsPullback (Spec.map sectionRing) affine.fromSpec intoCurve (F.marks k)
  generator : ring
  generator_regular : generator ∈ nonZeroDivisorsRight ring
  kernel_generator : RingHom.ker sectionRing.hom = Ideal.span {generator}

set_option maxHeartbeats 1900000 in
-- The actual local chart expressions retain their full scheme and module data.
/-- The actual closed marked section is regular principal near every
original base point, on a genuine Cartesian affine chart. -/
theorem markedCartierChart_exists {S : Scheme.{0}} {g n : ℕ}
    (F : PointedPrestableFamily S g n) (k : Fin n) (x : S) :
    Nonempty (MarkedCartierChart F k x) := by
  obtain ⟨C⟩ := prestableMarkedAffineSectionChart_exists F k x
  let R := Γ(S, C.baseOpen)
  let A := C.ring
  let j := C.baseAffine.fromSpec
  let p := F.projection
  let G := cartesianPrestableFamily F j
  let : Algebra R A := C.ground.hom.toAlgebra
  let : Algebra.IsStandardSmooth R A := C.standardSmooth
  let q : A →ₐ[R] R := {
    C.sectionRing.hom with
    commutes' y := congrArg (fun m : R ⟶ R => m y) C.sectionRing_ground }
  let v : Spec A ⟶ G.curve :=
    pullback.lift C.intoCurve (Spec.map C.ground) C.intoCurve_ground
  have hv₀ : v ≫ pullback.fst p j = C.intoCurve := pullback.lift_fst _ _ _
  have hv₁ : v ≫ pullback.snd p j = Spec.map C.ground := pullback.lift_snd _ _ _
  let : IsOpenImmersion (v ≫ pullback.fst p j) := hv₀.symm ▸ C.open_intoCurve
  let : IsOpenImmersion v := IsOpenImmersion.of_comp v (pullback.fst p j)
  have hs : Spec.map C.sectionRing ≫ v = G.marks k := by
    apply pullback.hom_ext
    · rw [Category.assoc, hv₀, C.intoCurve_mark]
      exact (cartesianMarks_fst p j F.marks F.section_eq k).symm
    · rw [Category.assoc, hv₁, ← Spec.map_comp, C.sectionRing_ground, Spec.map_id R]
      exact (G.section_eq k).symm
  let x₀ := C.baseAffine.isoSpec.hom ⟨x, C.point_mem⟩
  obtain ⟨_, _, _, _, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := R) (S := A)
  let : Algebra.IsStandardSmoothOfRelativeDimension P.dimension R A :=
    P.isStandardSmoothOfRelativeDimension rfl
  have hDim := prestableMarkedAffineChart_relativeDimension_eq_one
    (d := P.dimension) q G k v x₀ hv₁ hs
  let : Algebra.IsStandardSmoothOfRelativeDimension 1 R A :=
    hDim ▸ P.isStandardSmoothOfRelativeDimension rfl
  obtain ⟨d, _, s, hS, e, hKer, hReg⟩ :=
    actualStandardSmoothLineMarkedIdeal_regularPrincipal_over_any_base q
  let B := Localization.Away d
  let i := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let Q := Spec.map (CommRingCat.ofHom s.toRingHom)
  let g := CommRingCat.ofHom (algebraMap R B)
  let : IsOpenImmersion i := IsOpenImmersion.of_isLocalization d
  let : IsOpenImmersion C.intoCurve := C.open_intoCurve
  have hGround : g ≫ CommRingCat.ofHom s.toRingHom = 𝟙 R :=
    CommRingCat.hom_ext (RingHom.ext s.commutes)
  have hi : i ≫ Spec.map C.ground = Spec.map g := by
    rw [← Spec.map_comp]
    rfl
  have hQ : Q ≫ i = Spec.map C.sectionRing := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hS))
  have hPr : (i ≫ C.intoCurve) ≫ p = Spec.map g ≫ j := by
    rw [Category.assoc, C.intoCurve_ground, ← Category.assoc, hi]
  have hM : Q ≫ (i ≫ C.intoCurve) = j ≫ F.marks k := by
    rw [← Category.assoc, hQ, C.intoCurve_mark]
  have hSec : Q ≫ Spec.map g = 𝟙 _ := by
    rw [← Spec.map_comp, hGround]
    exact Spec.map_id R
  exact ⟨{
    V := C.baseOpen
    affine := C.baseAffine
    point := C.point_mem
    ring := CommRingCat.of B
    ground := g
    sectionRing := CommRingCat.ofHom s.toRingHom
    sectionRing_ground := hGround
    intoCurve := i ≫ C.intoCurve
    intoCurve_ground := hPr
    intoCurve_mark := hM
    section_cartesian := BaseChange.sectionChart_isPullback p (F.marks k)
      (F.section_eq k) (Spec.map g) Q hSec j (i ≫ C.intoCurve) hPr hM
    generator := e
    generator_regular := hReg
    kernel_generator := hKer }⟩
open TopologicalSpace WP.Geometry.OriginalMarkedCartier
variable {S : Scheme.{0}} {g n : ℕ} (F : PointedPrestableFamily S g n) (k : Fin n)

set_option maxHeartbeats 1900000 in
-- The actual local chart expressions retain their full scheme and module data.
/-- The actual closed marking ideal is generated by a non-zero-divisor on
any one of its Cartesian affine section charts. -/
theorem markedCartierChart_ideal {x : S} (C : MarkedCartierChart F k x) :
    letI := C.open_intoCurve
    let U : F.curve.affineOpens :=
      ⟨C.intoCurve ''ᵁ ⊤, (isAffineOpen_top (Spec C.ring)).image_of_isOpenImmersion _⟩
    ∃ r : Γ(F.curve, U.val),
      (F.marks k).ker.ideal U = Ideal.span {r} ∧
      r ∈ nonZeroDivisorsRight Γ(F.curve, U.val) := by
  let : IsClosedImmersion (F.marks k) := prestableMarked_section_isClosedImmersion F k
  let : IsOpenImmersion C.intoCurve := C.open_intoCurve
  let W : (Spec C.ring).affineOpens := ⟨⊤, isAffineOpen_top (Spec C.ring)⟩
  let U : F.curve.affineOpens := ⟨C.intoCurve ''ᵁ W, W.2.image_of_isOpenImmersion _⟩
  let e₀ := (C.intoCurve.appIso W.val).commRingCatIsoToRingEquiv
  let e₁ := (Scheme.ΓSpecIso C.ring).commRingCatIsoToRingEquiv
  let e := e₀.trans e₁
  let I := (F.marks k).ker.ideal U
  have hChart := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion
    (F.marks k) (Spec.map C.sectionRing) C.affine.fromSpec C.intoCurve
    C.section_cartesian W
  have hKer := specMap_kernel_top C.ring (Γ(S, C.V)) C.sectionRing
  rw [C.kernel_generator] at hKer
  have hI : I = (Ideal.span {C.generator}).comap e.toRingHom := by
    ext r
    change r ∈ I ↔ e₁ (e₀ r) ∈ Ideal.span {C.generator}
    have hr := SetLike.ext_iff.mp (hChart.symm.trans hKer) (e₀ r)
    change e₀.symm (e₀ r) ∈ I ↔ e₁ (e₀ r) ∈ Ideal.span {C.generator} at hr
    rwa [RingEquiv.symm_apply_apply] at hr
  change ∃ r : Γ(F.curve, U.val), I = Ideal.span {r} ∧
    r ∈ nonZeroDivisorsRight Γ(F.curve, U.val)
  refine ⟨e.symm C.generator, hI.trans (span_comap_equiv e C.generator), ?_⟩
  intro r hr
  apply e.injective
  rw [map_zero]
  apply C.generator_regular (e r)
  calc
    e r * C.generator = e r * e (e.symm C.generator) := by rw [e.apply_symm_apply]
    _ = 0 := by rw [← map_mul, hr, map_zero]

set_option maxHeartbeats 1900000 in
-- The actual local chart expressions retain their full scheme and module data.
private theorem ideal_top_off_support {X : Scheme.{0}} (I : X.IdealSheafData) (U : X.affineOpens)
    (h : Disjoint (I.support : Set X) (U.val : Set X)) : I.ideal U = ⊤ := by
  apply PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp
  have hDisj := I.coe_support_inter U
  have hImage := U.property.fromSpec_image_zeroLocus (I.ideal U)
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx' : U.property.fromSpec x ∈ X.zeroLocus (U := U.val) (I.ideal U) ∩ (U.val : Set X) := by
    rw [← hImage]
    exact ⟨x, hx, rfl⟩
  rw [← hDisj, Set.disjoint_iff_inter_eq_empty.mp h] at hx'
  exact hx'

set_option maxHeartbeats 1900000 in
-- The actual local chart expressions retain their full scheme and module data.
/-- The global defining ideal of each actual prestable marking is locally
principal with a regular generator at every point of the original curve. -/
theorem markedIdeal_effectiveCartier (y : F.curve) :
    ∃ (U : F.curve.affineOpens) (r : Γ(F.curve, U.val)),
      y ∈ U.val ∧ (F.marks k).ker.ideal U = Ideal.span {r} ∧
      r ∈ nonZeroDivisorsRight Γ(F.curve, U.val) := by
  classical
  let σ := F.marks k
  let : IsClosedImmersion σ := prestableMarked_section_isClosedImmersion F k
  by_cases hy : y ∈ Set.range σ
  · obtain ⟨x, rfl⟩ := hy
    obtain ⟨C⟩ := markedCartierChart_exists F k x
    let : IsOpenImmersion C.intoCurve := C.open_intoCurve
    let U : F.curve.affineOpens :=
      ⟨C.intoCurve ''ᵁ ⊤, (isAffineOpen_top (Spec C.ring)).image_of_isOpenImmersion _⟩
    obtain ⟨r, hr, hreg⟩ := markedCartierChart_ideal F k C
    refine ⟨U, r, ?_, hr, hreg⟩
    have hx : x ∈ (C.V : Set S) := C.point
    obtain ⟨t, ht⟩ := C.affine.range_fromSpec.symm ▸ hx
    change σ x ∈ C.intoCurve ''ᵁ ⊤
    rw [Scheme.Hom.image_top_eq_opensRange]
    refine ⟨Spec.map C.sectionRing t, ?_⟩
    have h := congrArg (fun f : Spec Γ(S, C.V) ⟶ F.curve => f t) C.intoCurve_mark
    exact h.trans (congrArg σ ht)
  · have hSupp : (σ.ker.support : Set F.curve) = Set.range σ := by
      rw [Scheme.Hom.support_ker, σ.isClosedEmbedding.isClosed_range.closure_eq]
    let O : F.curve.Opens :=
      ⟨(σ.ker.support : Set F.curve)ᶜ, σ.ker.support.isClosed.isOpen_compl⟩
    have hO : y ∈ O := by simpa only [O, Opens.mem_mk, Set.mem_compl_iff, hSupp] using hy
    obtain ⟨_, ⟨U, hU, rfl⟩, hyU, hUO⟩ :=
      F.curve.isBasis_affineOpens.exists_subset_of_mem_open hO O.2
    have hDisj : Disjoint (σ.ker.support : Set F.curve) (U : Set F.curve) :=
      Set.disjoint_left.mpr fun _ hx hxU => (hUO hxU) hx
    exact ⟨⟨U, hU⟩, 1, hyU, (ideal_top_off_support σ.ker ⟨U, hU⟩ hDisj).trans
      Ideal.span_singleton_one.symm, one_mem _⟩

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog
