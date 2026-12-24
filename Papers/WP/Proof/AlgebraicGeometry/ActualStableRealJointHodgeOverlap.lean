import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeCommon

/-! Independence under refinement and composition of the induced action on native H¹. -/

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

variable {K L : Type u} [CommRing K] [CommRing L] {X Y : Scheme.{u}}
    {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of L)} {g : Y ⟶ X}
    {n m : ℕ} (U : Fin n → X.Opens) (V : Fin m → X.Opens)

def ReadsOn (g : Y ⟶ X) [IsAffineHom g]
    (a : ∀ i, IsAffineOpen (U i)) (b : iSup U = ⊤)
    (F : nativeAffineStructureCohomology q 1 → nativeAffineStructureCohomology p 1) : Prop :=
  ∀ s : Cocycles q U, ∃ t : Cocycles p (affinePulledCover (g := g) U),
    F (readClass q U a b s) = readClass p _ (fun i => (a i).preimage g)
      (g.iSup_preimage_eq_top b) t ∧ SectionPull U g s t

variable [IsAffineHom g]
    {a : ∀ i, IsAffineOpen (U i)} {b : iSup U = ⊤}
    {c : ∀ i, IsAffineOpen (V i)} {d : iSup V = ⊤}
    {F G : nativeAffineStructureCohomology q 1 → nativeAffineStructureCohomology p 1}

theorem same_pull (r : Fin m → Fin n) (h : ∀ i, V i ≤ U (r i))
    (hf : ReadsOn U g a b F) (hg : ReadsOn V g c d G) : F = G := by
  funext x
  obtain ⟨s,rfl⟩ := read_surjective U q a b x
  obtain ⟨t,ht,pt⟩ := hf s
  obtain ⟨v,hv,pv⟩ := hg (restrictLinear q U V r h s)
  have he := pull_restrict U V r h s t pt
  have eq := pull_unique _ pv he
  rw [read_restrict q U V r h a b c d s] at hv
  rw [ht,hv,eq]
  exact (read_restrict p _ _ r (fun i => (Opens.map g.base).monotone (h i))
    (fun i => (a i).preimage g) (g.iSup_preimage_eq_top b)
    (fun i => (c i).preimage g) (g.iSup_preimage_eq_top d) t).symm

theorem compose_read {M : Type u} [CommRing M] {Z : Scheme.{u}}
    {o : Z ⟶ Spec (CommRingCat.of M)} {f : Z ⟶ Y} [IsAffineHom f]
    {D : nativeAffineStructureCohomology p 1 → nativeAffineStructureCohomology o 1}
    (hf : ReadsOn U g a b F)
    (hd : ReadsOn (affinePulledCover (g := g) U) f
      (fun i => (a i).preimage g) (g.iSup_preimage_eq_top b) D) :
    ReadsOn U (f ≫ g) a b (D ∘ F) := by
  intro s
  obtain ⟨t,ht,pt⟩ := hf s
  obtain ⟨v,hv,pv⟩ := hd t
  refine ⟨v, (congrArg D ht).trans hv, ?_⟩
  intro i j
  rw [pv i j, pt i j]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.Hodge
