import Papers.WP.Proof.AlgebraicGeometry.StableMarkedCotangentLocalLine
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothLineMarkedIdeal

/-! The actual stable section has a regular-principal defining ideal
in its original affine charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

/-- An actual affine chart of the original stable section on which its
defining Cartier ideal is the kernel of the original augmentation. -/
structure ActualStableMarkedCartierChart {S : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily S g n) (k : Fin n) (x : S) where
  V : S.Opens
  affine : IsAffineOpen V
  point : x ∈ V
  ring : CommRingCat.{0}
  ground : Γ(S, V) ⟶ ring
  sectionRing : ring ⟶ Γ(S, V)
  sectionRing_ground : ground ≫ sectionRing = 𝟙 _
  intoCurve : Spec ring ⟶ F.prestable.curve
  [open_intoCurve : IsOpenImmersion intoCurve]
  intoCurve_ground : intoCurve ≫ F.prestable.projection = Spec.map ground ≫ affine.fromSpec
  intoCurve_mark : Spec.map sectionRing ≫ intoCurve = affine.fromSpec ≫ F.prestable.marks k
  section_cartesian :
    IsPullback (Spec.map sectionRing) affine.fromSpec intoCurve (F.prestable.marks k)
  generator : ring
  generator_regular : generator ∈ nonZeroDivisorsRight ring
  kernel_generator : RingHom.ker sectionRing.hom = Ideal.span {generator}

set_option maxHeartbeats 1900000 in
-- The actual local chart expressions retain their full scheme and module data.
/-- The actual closed marked section is regular principal near every
original base point, on a genuine Cartesian affine chart. -/
theorem actualStableMarkedCartierChart_exists_over_any_base {S : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily S g n) (k : Fin n) (x : S) :
    Nonempty (ActualStableMarkedCartierChart F k x) := by
  obtain ⟨C⟩ := stableMarkedAffineSectionChart_exists F k x
  let R := Γ(S, C.baseOpen)
  let A := C.ring
  let j := C.baseAffine.fromSpec
  let p := F.prestable.projection
  let G := cartesianStableFamily F j
  let : Algebra R A := C.ground.hom.toAlgebra
  let : Algebra.IsStandardSmooth R A := C.standardSmooth
  let q : A →ₐ[R] R := {
    C.sectionRing.hom with
    commutes' y := congrArg (fun m : R ⟶ R => m y) C.sectionRing_ground }
  let v : Spec A ⟶ G.prestable.curve :=
    pullback.lift C.intoCurve (Spec.map C.ground) C.intoCurve_ground
  have hv₀ : v ≫ pullback.fst p j = C.intoCurve := pullback.lift_fst _ _ _
  have hv₁ : v ≫ pullback.snd p j = Spec.map C.ground := pullback.lift_snd _ _ _
  let : IsOpenImmersion (v ≫ pullback.fst p j) := hv₀.symm ▸ C.open_intoCurve
  let : IsOpenImmersion v := IsOpenImmersion.of_comp v (pullback.fst p j)
  have hs : Spec.map C.sectionRing ≫ v = G.prestable.marks k := by
    apply pullback.hom_ext
    · rw [Category.assoc, hv₀, C.intoCurve_mark]
      exact (cartesianMarks_fst p j F.prestable.marks F.prestable.section_eq k).symm
    · rw [Category.assoc, hv₁, ← Spec.map_comp, C.sectionRing_ground, Spec.map_id R]
      exact (G.prestable.section_eq k).symm
  let x₀ := C.baseAffine.isoSpec.hom ⟨x, C.point_mem⟩
  obtain ⟨_, _, _, _, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := R) (S := A)
  let : Algebra.IsStandardSmoothOfRelativeDimension P.dimension R A :=
    P.isStandardSmoothOfRelativeDimension rfl
  have hDim := stableMarkedAffineChart_relativeDimension_eq_one (d := P.dimension) q G k v x₀ hv₁ hs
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
  have hM : Q ≫ (i ≫ C.intoCurve) = j ≫ F.prestable.marks k := by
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
    section_cartesian := BaseChange.sectionChart_isPullback p (F.prestable.marks k)
      (F.prestable.section_eq k) (Spec.map g) Q hSec j (i ≫ C.intoCurve) hPr hM
    generator := e
    generator_regular := hReg
    kernel_generator := hKer }⟩


/-- The original locally Noetherian form. -/
theorem actualStableMarkedCartierChart_exists {S : Scheme.{0}} [IsLocallyNoetherian S] {g n : ℕ}
    (F : StableMarkedCurveFamily S g n) (k : Fin n) (x : S) :
    Nonempty (ActualStableMarkedCartierChart F k x) :=
  actualStableMarkedCartierChart_exists_over_any_base F k x
end WP.AlgebraicGeometry.MarkedCurves
