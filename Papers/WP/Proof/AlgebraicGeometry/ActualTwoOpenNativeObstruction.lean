import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenCechObstructionRefinement
import Papers.WP.Proof.AlgebraicGeometry.NativeSheafCechH1LinearComparison
import Papers.WP.Proof.AlgebraicGeometry.NativeStructureCohomologyZero
import Papers.WP.Proof.Geometry.Node.ProjectiveLineGlobalSections
import Mathlib.Topology.NoetherianSpace

/-! The actual overlap obstruction is tested in the native first
structure cohomology of the original curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))

/-- The original field action on the structure sections of an actual open. -/
@[instance_reducible]
def actualOpenGroundAlgebra (U : X.Opens) : Algebra K Γ(X, U) :=
  ((X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom.comp
    (WP.Geometry.GroundSections.constants q).hom).toAlgebra

private abbrev F := structureModuleSheaf X (WP.Geometry.GroundSections.constants q).hom

set_option maxHeartbeats 890000 in
-- Each chosen affine chart is carried into the literal original open by its inclusion.
private theorem exists_twoOpenFiniteAffineRefinement [NoetherianSpace X]
    (O : Bool → X.Opens) :
    ∃ (m : ℕ) (R : Fin m → CommRingCat.{0}) (f : ∀ i, Spec (R i) ⟶ X)
      (label : Fin m → Bool) (hOpen : ∀ i, IsOpenImmersion (f i)),
      letI := hOpen
      (∀ i, (f i).opensRange ≤ O (label i)) ∧
      (∀ b, (⨆ i : {i // label i = b}, (f i.val).opensRange) = O b) := by
  classical
  let : ∀ b : Bool, CompactSpace ((O b).toScheme) := fun b =>
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact (O b : Set X))
  let C (b : Bool) := (O b).toScheme.affineCover.finiteSubcover
  let T := Σ b, (C b).I₀
  let m := Fintype.card T
  let e : Fin m ≃ T := (Fintype.equivFin T).symm
  let A (i : T) := (C i.1).X i.2
  let : ∀ i : T, IsAffine (A i) := fun i => by dsimp [A, C]; infer_instance
  let R (i : Fin m) := Γ(A (e i), ⊤)
  let f (i : Fin m) : Spec (R i) ⟶ X :=
    (A (e i)).isoSpec.inv ≫ (C (e i).1).f (e i).2 ≫ (O (e i).1).ι
  let label (i : Fin m) := (e i).1
  let hOpen (i : Fin m) : IsOpenImmersion (f i) := by
    dsimp [f]
    infer_instance
  let := hOpen
  have hLe (i : Fin m) : (f i).opensRange ≤ O (label i) := by
    rintro x ⟨v,rfl⟩
    exact ((C (e i).1).f (e i).2 ((A (e i)).isoSpec.inv v)).property
  refine ⟨m,R,f,label,hOpen,hLe,fun b => ?_⟩
  apply le_antisymm
  · exact iSup_le fun i => (hLe i.val).trans (le_of_eq (congrArg O i.property))
  · intro x hx
    obtain ⟨v,hv⟩ := (C b).covers ⟨x,hx⟩
    let a : T := ⟨b, (C b).idx ⟨x,hx⟩⟩
    obtain ⟨i,hi⟩ := e.surjective a
    have hl : label i = b := congrArg Sigma.fst hi
    apply Opens.mem_iSup.mpr
    refine ⟨⟨i,hl⟩,?_⟩
    change x ∈ (f i).opensRange
    let w : A (e i) := hi.symm ▸ v
    refine ⟨(A (e i)).isoSpec.hom w, ?_⟩
    change (O (e i).1).ι ((C (e i).1).f (e i).2
      ((A (e i)).isoSpec.inv ((A (e i)).isoSpec.hom w))) = x
    have hw : (A (e i)).isoSpec.inv ((A (e i)).isoSpec.hom w) = w := by
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
      rfl
    rw [hw]
    have hg {a b : T} (h : a = b) (w : A b) :
        (O a.1).ι ((C a.1).f a.2 (h.symm ▸ w)) = (O b.1).ι ((C b.1).f b.2 w) := by
      cases h
      rfl
    exact (hg hi v).trans (congrArg (O b).ι hv)

set_option maxHeartbeats 900000 in
-- The labelled Čech class uses the literal structure scalar action on every original section.
/-- A genuine linear overlap obstruction takes values in the original
native first cohomology. A zero obstruction lifts to actual local sections. -/
theorem exists_actualTwoOpenNativeObstruction [NoetherianSpace X]
    (O : Bool → X.Opens) (hCov : iSup O = ⊤) :
    letI := actualOpenGroundAlgebra q (O false ⊓ O true)
    ∃ B : Γ(X, O false ⊓ O true) →ₗ[K] nativeStructureCohomology q 1,
      ∀ z, B z = 0 → ∃ s₀ : Γ(X, O false), ∃ s₁ : Γ(X, O true),
        (X.presheaf.map (homOfLE (inf_le_right : O false ⊓ O true ≤ O true)).op) s₁ -
          (X.presheaf.map (homOfLE (inf_le_left : O false ⊓ O true ≤ O false)).op) s₀ = z := by
  let := actualOpenGroundAlgebra q (O false ⊓ O true)
  obtain ⟨m,R,f,label,hOpen,hLe,hPart⟩ := exists_twoOpenFiniteAffineRefinement O
  let : ∀ i, IsOpenImmersion (f i) := hOpen
  let U (i : Fin m) := (f i).opensRange
  have hTop : iSup U = ⊤ := by
    apply eq_top_iff.mpr
    intro x hx
    have hxO : x ∈ iSup O := hCov.symm ▸ hx
    obtain ⟨b,hb⟩ := Opens.mem_iSup.mp hxO
    have hxU : x ∈ (⨆ i : {i // label i = b}, U i.val) := (hPart b).symm ▸ hb
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hxU
    exact Opens.mem_iSup.mpr ⟨i.val,hi⟩
  let e := finiteAffineCoverCechLinearEquivStructureH1 q R f hTop
  let a := actualTwoOpenObstructionOnRefinement (F q) O U label hLe
  refine ⟨e.toLinearMap.comp a, fun z hz => ?_⟩
  have hz' : a z = 0 := e.injective (hz.trans (e.map_zero).symm)
  exact actualTwoOpenObstructionOnRefinement_zero_lifts (F q) O U label hLe hPart z hz'

end WP.AlgebraicGeometry.MarkedCurves
