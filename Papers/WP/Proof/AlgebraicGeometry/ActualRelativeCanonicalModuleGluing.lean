import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalModuleTransition
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineUnitGluing

/-! The framed canonical modules glue over the actual original curve using
the transition units furnished by the fundamental differential. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)}

/-- A choice of actual affine canonical frame around every original point. -/
def actualRelativeCanonicalModuleFrameChoice_arbitraryBase
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (hNodal : ∀ (K : Type) [Field K] (f : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)),
      AtWorstNodal (pullback.snd p f)) (x : X) : ActualRelativeCanonicalModuleFrame p x :=
  Classical.choice (exists_actualRelativeCanonicalModuleFrame_arbitraryBase p hNodal x)

/-- The original chosen affine frame over a locally Noetherian affine base. -/
def actualRelativeCanonicalModuleFrameChoice
    [IsLocallyNoetherian (Spec (CommRingCat.of R))]
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (hNodal : ∀ (K : Type) [Field K] (f : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)),
      AtWorstNodal (pullback.snd p f)) (x : X) : ActualRelativeCanonicalModuleFrame p x :=
  Classical.choice (exists_actualRelativeCanonicalModuleFrame p hNodal x)

variable [X.IsSeparated]
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)

private abbrev O (i : X) := (F i).originalOpen
private abbrev T (i j k : X) := O F i ⊓ (O F j ⊓ O F k)
private abbrev res {U V : X.Opens} (h : V ≤ U) := X.presheaf.map (homOfLE h).op

private theorem overlapAffine (i j : X) : IsAffineOpen (O F i ⊓ O F j) :=
  (F i).originalOpen_isAffine.inf (F j).originalOpen_isAffine

/-- The original comparison of frame `j` with frame `i` on their actual overlap. -/
def actualCanonicalModuleTransition (i j : X) : Γ(X, O F i ⊓ O F j) :=
  (F j).transition (F i) (overlapAffine F i j) inf_le_right inf_le_left

/-- Restriction to a smaller actual affine open reads the same original coefficient. -/
theorem actualCanonicalModuleTransition_restrict (i j : X) {V : X.Opens}
    (hV : IsAffineOpen V) (h : V ≤ O F i ⊓ O F j) :
    res h (actualCanonicalModuleTransition F i j) =
      ((F j).transition (F i) hV (h.trans inf_le_right) (h.trans inf_le_left) : Γ(X, V)) :=
  (F j).transition_restrict (F i) (overlapAffine F i j) hV inf_le_right inf_le_left h

private theorem transition_diag (i : X) :
    res (show O F i ≤ O F i ⊓ O F i from le_inf le_rfl le_rfl)
      (actualCanonicalModuleTransition F i i) = 1 := by
  rw [actualCanonicalModuleTransition_restrict F i i (F i).originalOpen_isAffine]
  rw [(F i).transition_refl (F i).originalOpen_isAffine le_rfl]
  rfl

/-- The original frame comparisons satisfy the triple-overlap cocycle. -/
theorem actualCanonicalModuleTransition_cocycle (i j k : X) :
    res (show T F i j k ≤ O F i ⊓ O F j from
        le_inf inf_le_left (inf_le_right.trans inf_le_left))
        (actualCanonicalModuleTransition F i j) *
      res (show T F i j k ≤ O F j ⊓ O F k from inf_le_right)
        (actualCanonicalModuleTransition F j k) =
    res (show T F i j k ≤ O F i ⊓ O F k from
        le_inf inf_le_left (inf_le_right.trans inf_le_right))
        (actualCanonicalModuleTransition F i k) := by
  let hT : IsAffineOpen (T F i j k) := (F i).originalOpen_isAffine.inf (overlapAffine F j k)
  let h₁ : T F i j k ≤ O F i := inf_le_left
  let h₂ : T F i j k ≤ O F j := inf_le_right.trans inf_le_left
  let h₃ : T F i j k ≤ O F k := inf_le_right.trans inf_le_right
  rw [actualCanonicalModuleTransition_restrict F i j hT,
    actualCanonicalModuleTransition_restrict F j k hT,
    actualCanonicalModuleTransition_restrict F i k hT]
  change ((F j).transition (F i) hT h₂ h₁ : Γ(X, T F i j k)) *
    ((F k).transition (F j) hT h₃ h₂ : Γ(X, T F i j k)) =
    ((F k).transition (F i) hT h₃ h₁ : Γ(X, T F i j k))
  rw [mul_comm]
  exact congrArg Units.val ((F k).transition_trans (F j) (F i) hT h₃ h₂ h₁)

/-- The actual canonical coefficient lines glue on the original total curve. -/
def actualCanonicalModuleAtlasLine : X.Modules :=
  actualZariskiGluedLine (O F) (actualCanonicalModuleTransition F)

/-- The chosen original affine frame trivializes the glued module on its image. -/
def actualCanonicalModuleAtlasLine_frame (i : X) :
    (actualCanonicalModuleAtlasLine F).restrict (O F i).ι ≅
      SheafOfModules.unit (O F i).toScheme.ringCatSheaf := by
  let M := actualCanonicalModuleAtlasLine F
  let e := actualZariskiGluedLine_overFrame (O F) (actualCanonicalModuleTransition F)
    (transition_diag F) (actualCanonicalModuleTransition_cocycle F) i
  let unitX := SheafOfModules.unit X.ringCatSheaf
  exact ((Scheme.Modules.overFunctorEquiv (O F i)).app M).symm ≪≫
    (Scheme.Modules.overEquiv (O F i)).functor.mapIso e ≪≫
    (Scheme.Modules.overFunctorEquiv (O F i)).app unitX ≪≫
    Scheme.Modules.restrictUnitIso (O F i).ι

/-- The actual sections on a subopen of an original canonical chart
have the original affine frame coefficients. -/
def actualCanonicalModuleAtlasLine_sectionFrame {W : X.Opens} {i : X} (h : W ≤ O F i) :
    Γ(actualCanonicalModuleAtlasLine F, W) ≃ₗ[Γ(X, W)] Γ(X, W) :=
  actualZariskiGluedLine_sectionFrame (O F) (actualCanonicalModuleTransition F)
    (transition_diag F) (actualCanonicalModuleTransition_cocycle F) h

/-- The original canonical atlas section coefficients commute with
restriction to every smaller open of the chosen chart. -/
theorem actualCanonicalModuleAtlasLine_sectionFrame_restrict {W V : X.Opens} {i : X}
    (h : W ≤ O F i) (k : V ≤ W) (t : Γ(actualCanonicalModuleAtlasLine F, W)) :
    actualCanonicalModuleAtlasLine_sectionFrame F (k.trans h)
      ((actualCanonicalModuleAtlasLine F).val.presheaf.map (homOfLE k).op t) =
        res k (actualCanonicalModuleAtlasLine_sectionFrame F h t) :=
  actualZariskiGluedLine_sectionFrame_restrict (O F) (actualCanonicalModuleTransition F)
    (transition_diag F) (actualCanonicalModuleTransition_cocycle F) h k t

/-- On an original affine subopen the actual canonical atlas sections
are the actual canonical coefficient module of the refined chart. -/
def actualCanonicalModuleAtlasLine_affineSectionEquiv {W : X.Opens} {i : X}
    (hW : IsAffineOpen W) (h : W ≤ O F i) :
    letI := actualAffineMapAlgebra (hW.fromSpec ≫ p)
    Γ(actualCanonicalModuleAtlasLine F, W) ≃ₗ[Γ(X, W)]
      ((F i).overlapCanonicalLine hW h).coefficientModule :=
  (actualCanonicalModuleAtlasLine_sectionFrame F h).trans ((F i).overlapCanonicalFrame hW h)

set_option maxHeartbeats 950000 in
-- Read the actual section in both canonical frames on the same original affine ring.
/-- The two affine identifications of the actual original section agree
under the canonical comparison preserving the fundamental differential. -/
theorem actualCanonicalModuleAtlasLine_affineSectionEquiv_compare {W : X.Opens}
    {i j : X} (hW : IsAffineOpen W) (h : W ≤ O F i) (k : W ≤ O F j)
    (t : Γ(actualCanonicalModuleAtlasLine F, W)) :
    letI := actualAffineMapAlgebra (hW.fromSpec ≫ p)
    (((F i).overlapCanonicalLine hW h).compare ((F j).overlapCanonicalLine hW k)).val
        (actualCanonicalModuleAtlasLine_affineSectionEquiv F hW h t) =
      actualCanonicalModuleAtlasLine_affineSectionEquiv F hW k t := by
  let := actualAffineMapAlgebra (hW.fromSpec ≫ p)
  let A := (F i).overlapCanonicalFrame hW h
  let B := (F j).overlapCanonicalFrame hW k
  let e := (((F i).overlapCanonicalLine hW h).compare ((F j).overlapCanonicalLine hW k)).val
  let a := actualCanonicalModuleAtlasLine_sectionFrame F h t
  let b := actualCanonicalModuleAtlasLine_sectionFrame F k t
  have hc : b = res (le_inf k h) (actualCanonicalModuleTransition F j i) * a :=
    actualZariskiGluedLine_sectionFrame_transition (O F) (actualCanonicalModuleTransition F)
      (transition_diag F) (actualCanonicalModuleTransition_cocycle F) k h t
  rw [actualCanonicalModuleTransition_restrict F j i hW,
    (F i).transition_overlapCoefficient (F j) hW h k] at hc
  change b = B.symm (e (A 1)) * a at hc
  change e (A a) = B b
  rw [hc, mul_comm]
  calc
    e (A a) = a • e (A 1) := by rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
    _ = B (a * (B.symm (e (A 1)))) := by
      rw [← smul_eq_mul, map_smul, LinearEquiv.apply_symm_apply]

/-- The module glued from the actual original chart coefficients is locally free. -/
theorem actualCanonicalModuleAtlasLine_locallyFree :
    (actualCanonicalModuleAtlasLine F).IsLocallyFree := by
  apply actualZariskiGluedLine_locallyFree (O F) (actualCanonicalModuleTransition F)
    (transition_diag F) (actualCanonicalModuleTransition_cocycle F)
  apply eq_top_iff.mpr
  intro x _
  exact Opens.mem_iSup.mpr ⟨x, (F x).originalOpen_mem⟩

end WP.AlgebraicGeometry.MarkedCurves
