import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalChartGround
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! The actual affine chart intersections inherit the comparisons of the
original relative line, with their literal affine cocycle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 2400
set_option maxHeartbeats 1600000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalAffineChart

variable {R : Type} [CommRing R] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)}
  {x y z : X}

section ProvidedIntersection

variable {T : CommRingCat.{0}} (j : Spec T ⟶ X)
  (L : ActualRelativeCanonicalAffineChart p x)
  (k : Spec T ⟶ Spec L.ring) (hk : k ≫ L.toOriginal = j) [Etale k]

private abbrev ROnT (p : X ⟶ Spec (CommRingCat.of R)) (j : Spec T ⟶ X) : Algebra R T :=
  (Spec.preimage (j ≫ p)).hom.toAlgebra

/-- The actual grounded line on an affine scheme mapping to the overlap. -/
def groundedLineOn :
    letI := ROnT p j
    ActualRelativeAffineCanonicalLine R T := by
  letI := L.groundAlgebra
  letI := L.overlapAlgebra k
  letI := ROnT p j
  letI := L.overlapAlgebra_groundTower j k hk
  letI := L.overlapAlgebra_etale k
  exact L.groundedLine.affineRestriction (T := T)

/-- This line is the pullback of the actual chart line along the same
map to the affine intersection. -/
def groundedLineOn_pullback :
    letI := ROnT p j
    (Scheme.Modules.pullback k).obj L.line ≅ (L.groundedLineOn j k hk).sheaf := by
  letI := L.groundAlgebra
  letI := L.overlapAlgebra k
  letI := ROnT p j
  letI := L.overlapAlgebra_groundTower j k hk
  letI := L.overlapAlgebra_etale k
  have h : (Scheme.Modules.pullback k).obj L.line =
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap L.ring T)))).obj L.groundedLine.sheaf := by
    rw [L.overlapAlgebra_SpecMap k, L.groundedLine_sheaf]
  exact eqToIso h ≪≫ L.groundedLine.affineRestrictionSheafIso (T := T)

variable (M : ActualRelativeCanonicalAffineChart p y)
  (m : Spec T ⟶ Spec M.ring) (hm : m ≫ M.toOriginal = j) [Etale m]

/-- Compare the exact original lines on their actual affine intersection. -/
def lineCompareOn : (Scheme.Modules.pullback k).obj L.line ≅ (Scheme.Modules.pullback m).obj M.line := by
  letI := ROnT p j
  let e := ActualRelativeAffineCanonicalLine.compare (L.groundedLineOn j k hk) (M.groundedLineOn j m hm)
  exact L.groundedLineOn_pullback j k hk ≪≫ (tilde.functor T).mapIso e.val.toModuleIso ≪≫
    (M.groundedLineOn_pullback j m hm).symm

private theorem mapIso_conjugation_cocycle {C D : Type 1} [Category C] [Category D]
    (F : C ⥤ D) {A B C₀ : C} {A' B' C' : D}
    (a : A' ≅ F.obj A) (b : B' ≅ F.obj B) (c : C' ≅ F.obj C₀)
    (e : A ≅ B) (f : B ≅ C₀) (g : A ≅ C₀) (h : e ≪≫ f = g) :
    (a ≪≫ F.mapIso e ≪≫ b.symm) ≪≫ (b ≪≫ F.mapIso f ≪≫ c.symm) =
      a ≪≫ F.mapIso g ≪≫ c.symm := by
  rw [← h, F.mapIso_trans]
  ext1
  simp

variable (N : ActualRelativeCanonicalAffineChart p z)
  (n : Spec T ⟶ Spec N.ring) (hn : n ≫ N.toOriginal = j) [Etale n]

/-- The actual comparisons on a single affine triple intersection compose
through the same original differential. -/
theorem lineCompareOn_cocycle
    (frame : letI := ROnT p j
      T ≃ₗ[T] (N.groundedLineOn j n hn).coefficientModule) :
    L.lineCompareOn j k hk M m hm ≪≫ M.lineCompareOn j m hm N n hn =
      L.lineCompareOn j k hk N n hn := by
  let := ROnT p j
  let l := L.groundedLineOn j k hk
  let q := M.groundedLineOn j m hm
  let r := N.groundedLineOn j n hn
  let e := (l.compare q).val
  let f := (q.compare r).val
  let g := (l.compare r).val
  have h : e ≪≫ₗ f = g := ActualRelativeAffineCanonicalLine.compare_cocycle l q r frame
  have hc : e.toModuleIso ≪≫ f.toModuleIso = g.toModuleIso := by
    apply Iso.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    exact DFunLike.congr_fun h v
  exact mapIso_conjugation_cocycle (tilde.functor T)
    (L.groundedLineOn_pullback j k hk) (M.groundedLineOn_pullback j m hm)
    (N.groundedLineOn_pullback j n hn) e.toModuleIso f.toModuleIso g.toModuleIso hc

end ProvidedIntersection

section ActualIntersection

variable [X.IsSeparated] (L : ActualRelativeCanonicalAffineChart p x) (M : ActualRelativeCanonicalAffineChart p y)

private instance chartToOriginal_isOpenImmersion
    (K : ActualRelativeCanonicalAffineChart p z) : IsOpenImmersion K.toOriginal :=
  K.toOriginal_isOpenImmersion

/-- The literal original intersection of the two affine chart images. -/
def intersectionOpen : X.Opens := L.toOriginal.opensRange ⊓ M.toOriginal.opensRange

/-- The intersection is affine on the same original separated curve. -/
theorem intersectionOpen_isAffine : IsAffineOpen (L.intersectionOpen M) := by
  let := L.toOriginal_isOpenImmersion
  let := M.toOriginal_isOpenImmersion
  exact (isAffineOpen_opensRange L.toOriginal).inf (isAffineOpen_opensRange M.toOriginal)

/-- The affine spectrum map of the actual original intersection. -/
def intersectionToOriginal : Spec Γ(X, L.intersectionOpen M) ⟶ X :=
  (L.intersectionOpen_isAffine M).fromSpec

instance intersectionToOriginal_isOpenImmersion : IsOpenImmersion (L.intersectionToOriginal M) :=
  inferInstanceAs (IsOpenImmersion ((L.intersectionOpen_isAffine M).fromSpec))

private theorem intersectionToFirst_range :
    (↑(L.intersectionToOriginal M).opensRange : Set X) ⊆ ↑L.toOriginal.opensRange := by
  change (↑((L.intersectionOpen_isAffine M).fromSpec.opensRange) : Set X) ⊆ ↑L.toOriginal.opensRange
  rw [IsAffineOpen.opensRange_fromSpec]
  exact inf_le_left

private theorem intersectionToSecond_range :
    (↑(L.intersectionToOriginal M).opensRange : Set X) ⊆ ↑M.toOriginal.opensRange := by
  change (↑((L.intersectionOpen_isAffine M).fromSpec.opensRange) : Set X) ⊆ ↑M.toOriginal.opensRange
  rw [IsAffineOpen.opensRange_fromSpec]
  exact inf_le_right

/-- The first map of the actual original intersection to its two charts. -/
def intersectionToFirst : Spec Γ(X, L.intersectionOpen M) ⟶ Spec L.ring :=
  IsOpenImmersion.lift L.toOriginal (L.intersectionToOriginal M) (L.intersectionToFirst_range M)

/-- The first restriction lies over the exact original intersection. -/
theorem intersectionToFirst_comp : L.intersectionToFirst M ≫ L.toOriginal = L.intersectionToOriginal M := by
  exact IsOpenImmersion.lift_fac L.toOriginal (L.intersectionToOriginal M) (L.intersectionToFirst_range M)

/-- The second map of the actual original intersection to its two charts. -/
def intersectionToSecond : Spec Γ(X, L.intersectionOpen M) ⟶ Spec M.ring :=
  IsOpenImmersion.lift M.toOriginal (L.intersectionToOriginal M) (L.intersectionToSecond_range M)

/-- The second restriction lies over the exact original intersection. -/
theorem intersectionToSecond_comp : L.intersectionToSecond M ≫ M.toOriginal = L.intersectionToOriginal M := by
  exact IsOpenImmersion.lift_fac M.toOriginal (L.intersectionToOriginal M) (L.intersectionToSecond_range M)

/-- The affine graph intersection compares the two actual original lines. -/
def intersectionLineCompare : (Scheme.Modules.pullback (L.intersectionToFirst M)).obj L.line ≅
    (Scheme.Modules.pullback (L.intersectionToSecond M)).obj M.line := by
  let : IsOpenImmersion (L.intersectionToFirst M ≫ L.toOriginal) := by
    rw [intersectionToFirst_comp]
    exact inferInstanceAs (IsOpenImmersion ((L.intersectionOpen_isAffine M).fromSpec))
  let : IsOpenImmersion (L.intersectionToSecond M ≫ M.toOriginal) := by
    rw [intersectionToSecond_comp]
    exact inferInstanceAs (IsOpenImmersion ((L.intersectionOpen_isAffine M).fromSpec))
  letI : IsOpenImmersion (L.intersectionToFirst M) := IsOpenImmersion.of_comp _ L.toOriginal
  letI : IsOpenImmersion (L.intersectionToSecond M) := IsOpenImmersion.of_comp _ M.toOriginal
  exact L.lineCompareOn (L.intersectionToOriginal M) (L.intersectionToFirst M) (L.intersectionToFirst_comp M)
    M (L.intersectionToSecond M) (L.intersectionToSecond_comp M)

end ActualIntersection

end WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalAffineChart
