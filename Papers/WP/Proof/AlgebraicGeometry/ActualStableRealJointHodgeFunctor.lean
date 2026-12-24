import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeCechSections

/-! The original flat change of native cohomology is independent of the cover and composes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

universe u

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L] {X Y : Scheme.{u}}
    {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of L)} {g : Y ⟶ X}
    (H : IsPullback g p q (Spec.algebraMap K L)) [Module.Flat K L]
    [IsAffineHom (pullback.diagonal (terminal.from X))]

abbrev onOpens {n : ℕ} (U : Fin n → X.Opens) (a : ∀ i, IsAffineOpen (U i)) (b : iSup U = ⊤)
    (x : nativeAffineStructureCohomology q 1) :=
  nativeStructureH1_affineFlatChange_of_finiteAffineCover H U a b ((1 : L) ⊗ₜ[K] x)

theorem on_opens_read {n : ℕ} (U : Fin n → X.Opens)
    (a : ∀ i, IsAffineOpen (U i)) (b : iSup U = ⊤) :
    let _ : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
    ReadsOn U g a b (onOpens H U a b) := by
  let _ : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  exact fun s => native_pull_section H U a b s

theorem cover_independent {n m : ℕ} (U : Fin n → X.Opens) (V : Fin m → X.Opens)
    (a : ∀ i, IsAffineOpen (U i)) (b : iSup U = ⊤)
    (c : ∀ i, IsAffineOpen (V i)) (d : iSup V = ⊤) :
    onOpens H U a b = onOpens H V c d := by
  let _ : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  obtain ⟨k,W,l,r,hw,hs,hl,hr⟩ := common U V a b c d
  have hw' := on_opens_read H W hw hs
  exact (same_pull U W l hl (on_opens_read H U a b) hw').trans
    (same_pull V W r hr (on_opens_read H V c d) hw').symm

variable [CompactSpace X]

abbrev native (x : nativeAffineStructureCohomology q 1) :=
  nativeStructureH1_affineFlatChange H ((1 : L) ⊗ₜ[K] x)

set_option maxHeartbeats 1300000 in
-- Unfolding the native flat change identifies its chosen finite subcover and comparison.
private theorem one_cover :
    ∃ (n : ℕ) (U : Fin n → X.Opens) (a : ∀ i, IsAffineOpen (U i)) (b : iSup U = ⊤),
      native H = onOpens H U a b := by
  let A := X.affineCover.finiteSubcover
  let e := (Fintype.equivFin A.I₀).symm
  let U (j : Fin (Fintype.card A.I₀)) := (A.f (e j)).opensRange
  have hU (j : Fin (Fintype.card A.I₀)) : IsAffineOpen (U j) := by
    let : IsAffine (A.X (e j)) := by dsimp [A]; infer_instance
    exact isAffineOpen_opensRange (A.f (e j))
  have hCover : iSup U = ⊤ :=
    (e.surjective.iSup_comp (fun i => (A.f i).opensRange)).trans A.iSup_opensRange
  refine ⟨_,U,hU,hCover,?_⟩
  funext x
  unfold native onOpens nativeStructureH1_affineFlatChange
  rfl

theorem native_read {n : ℕ} (U : Fin n → X.Opens)
    (a : ∀ i, IsAffineOpen (U i)) (b : iSup U = ⊤) :
    let _ : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
    ReadsOn U g a b (native H) := by
  let _ : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  obtain ⟨m,V,c,d,h⟩ := one_cover H
  dsimp only
  rw [h,cover_independent H V U c d a b]
  exact on_opens_read H U a b

theorem native_comp {M : Type u} [CommRing M] [Algebra L M] [Algebra K M]
    [Module.Flat L M] [Module.Flat K M] {Z : Scheme.{u}} [CompactSpace Y]
    [IsAffineHom (pullback.diagonal (terminal.from Y))]
    {r : Z ⟶ Spec (CommRingCat.of M)} {f : Z ⟶ Y} {i : Z ⟶ X}
    (G : IsPullback f r p (Spec.algebraMap L M))
    (J : IsPullback i r q (Spec.algebraMap K M)) (e : f ≫ g = i)
    (x : nativeAffineStructureCohomology q 1) :
    nativeStructureH1_affineFlatChange G
      ((1 : M) ⊗ₜ[L] nativeStructureH1_affineFlatChange H ((1 : L) ⊗ₜ[K] x)) =
        nativeStructureH1_affineFlatChange J ((1 : M) ⊗ₜ[K] x) := by
  subst i
  let _ : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  let _ : IsAffineHom f := MorphismProperty.of_isPullback G.flip inferInstance
  obtain ⟨n,U,a,b,_⟩ := one_cover H
  have ht := compose_read U (native_read H U a b) (native_read G
    (affinePulledCover (g := g) U) (fun j => (a j).preimage g) (g.iSup_preimage_eq_top b))
  exact congrFun (same_pull U U id (fun _ => le_rfl) ht (native_read J U a b)) x

end WP.AlgebraicGeometry.MarkedCurves.Hodge
