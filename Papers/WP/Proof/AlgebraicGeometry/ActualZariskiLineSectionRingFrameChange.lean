import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionRingGrading
import Papers.WP.Proof.AlgebraicGeometry.GradedProjAlgebraEquiv

/-! Changing actual frames on one original open cover transports the
whole graded section ring by the exact powers of the change-of-frame units. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped DirectSum

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens)
  (u v : ∀ i j, Γ(X, O i ⊓ O j)) (c : ∀ i, Γ(X, O i)ˣ)

private abbrev res {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

local notation "Grade" => actualZariskiLinePowerSections O u
local notation "NewGrade" => actualZariskiLinePowerSections O v

private abbrev res₁ (i j : ι) : Γ(X, O i) →+* Γ(X, O i ⊓ O j) := res inf_le_left
private abbrev res₂ (i j : ι) : Γ(X, O j) →+* Γ(X, O i ⊓ O j) := res inf_le_right

private abbrev window (i : ι) := (⊤ : X.Opens) ⊓ O i
private abbrev overlap (i j : ι) := (⊤ : X.Opens) ⊓ (O i ⊓ O j)

private abbrev winLeft (i j : ι) : Γ(X, window O i) →+* Γ(X, overlap O i j) :=
  res (inf_le_inf_left _ inf_le_left)

private abbrev winRight (i j : ι) : Γ(X, window O j) →+* Γ(X, overlap O i j) :=
  res (inf_le_inf_left _ inf_le_right)

private abbrev pairRestrict (i j : ι) : Γ(X, O i ⊓ O j) →+* Γ(X, overlap O i j) :=
  res inf_le_right

private abbrev windowRestrict (i : ι) : Γ(X, O i) →+* Γ(X, window O i) :=
  res inf_le_right

private theorem winLeft_window (i j : ι) (x : Γ(X, O i)) :
    winLeft O i j (windowRestrict O i x) = pairRestrict O i j (res₁ O i j x) := by
  change (X.presheaf.map (homOfLE _).op) ((X.presheaf.map (homOfLE _).op) x) =
    (X.presheaf.map (homOfLE _).op) ((X.presheaf.map (homOfLE _).op) x)
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp]
  rfl

private theorem winRight_window (i j : ι) (x : Γ(X, O j)) :
    winRight O i j (windowRestrict O j x) = pairRestrict O i j (res₂ O i j x) := by
  change (X.presheaf.map (homOfLE _).op) ((X.presheaf.map (homOfLE _).op) x) =
    (X.presheaf.map (homOfLE _).op) ((X.presheaf.map (homOfLE _).op) x)
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp]
  rfl

variable (h : ∀ i j, res₁ O i j (c i : Γ(X, O i)) * u i j =
  v i j * res₂ O i j (c j : Γ(X, O j)))

/-- The same n-th power section in the new frames is obtained through
the actual n-th powers of the frame-change units. -/
def actualZariskiLinePowerSections_changeFrames (n : ℕ) : Grade n →+ NewGrade n where
  toFun a := ⟨fun i => windowRestrict O i (c i : Γ(X, O i)) ^ n * a.val i, by
    intro i j
    change winLeft O i j (windowRestrict O i (c i : Γ(X, O i)) ^ n * a.val i) =
      pairRestrict O i j (v i j ^ n) *
        winRight O i j (windowRestrict O j (c j : Γ(X, O j)) ^ n * a.val j)
    have ha : winLeft O i j (a.val i) = pairRestrict O i j (u i j ^ n) * winRight O i j (a.val j) :=
      a.property i j
    have hh := congrArg (pairRestrict O i j) (congrArg (fun x : Γ(X, O i ⊓ O j) => x ^ n) (h i j))
    simp only [map_mul, map_pow, mul_pow] at hh
    rw [map_mul, map_mul, ha]
    simp only [map_pow, winLeft_window, winRight_window]
    rw [← mul_assoc, hh, mul_assoc]⟩
  map_zero' := Subtype.ext (funext fun _ => mul_zero _)
  map_add' a b := Subtype.ext (funext fun _ => mul_add _ _ _)

/-- The actual frame change respects multiplication of original powers. -/
theorem actualZariskiLinePowerSections_changeFrames_mul {m n : ℕ} (a : Grade m) (b : Grade n) :
    actualZariskiLinePowerSections_changeFrames O u v c h (m + n)
        (actualZariskiLinePowerSections_mul O u a b) =
      actualZariskiLinePowerSections_mul O v
        (actualZariskiLinePowerSections_changeFrames O u v c h m a)
        (actualZariskiLinePowerSections_changeFrames O u v c h n b) := by
  apply Subtype.ext
  funext i
  change windowRestrict O i (c i : Γ(X, O i)) ^ (m + n) * (a.val i * b.val i) =
    (windowRestrict O i (c i : Γ(X, O i)) ^ m * a.val i) *
      (windowRestrict O i (c i : Γ(X, O i)) ^ n * b.val i)
  rw [pow_add]
  ac_rfl

/-- The actual change of original frames acts as a graded ring homomorphism. -/
def actualZariskiLineSectionRing_changeFramesHom :
    actualZariskiLineSectionRing O u →+* actualZariskiLineSectionRing O v :=
  DirectSum.toSemiring
    (fun n => (DirectSum.of NewGrade n).comp
      (actualZariskiLinePowerSections_changeFrames O u v c h n))
    (congrArg (DirectSum.of NewGrade 0) <| Subtype.ext <| funext fun i => by
      change windowRestrict O i (c i : Γ(X, O i)) ^ 0 * (↑(1 : ℤ) : Γ(X, window O i)) =
        (↑(1 : ℤ) : Γ(X, window O i))
      rw [pow_zero, one_mul]) (fun a b => by
      change DirectSum.of NewGrade _ (actualZariskiLinePowerSections_changeFrames O u v c h _
        (actualZariskiLinePowerSections_mul O u a b)) =
        DirectSum.of NewGrade _ (actualZariskiLinePowerSections_changeFrames O u v c h _ a) *
          DirectSum.of NewGrade _ (actualZariskiLinePowerSections_changeFrames O u v c h _ b)
      rw [actualZariskiLinePowerSections_changeFrames_mul]
      exact (actualZariskiLineSectionRing_of_mul_of O v _ _).symm)

/-- The graded ring comparison uses the same original chart change on
each homogeneous section. -/
theorem actualZariskiLineSectionRing_changeFramesHom_of (n : ℕ) (a : Grade n) :
    actualZariskiLineSectionRing_changeFramesHom O u v c h (DirectSum.of Grade n a) =
      DirectSum.of NewGrade n (actualZariskiLinePowerSections_changeFrames O u v c h n a) :=
  DirectSum.toSemiring_of _ _ _ n a

include h in
private theorem inverseFrameRelation (i j : ι) :
    res₁ O i j (↑((c i)⁻¹ : Γ(X, O i)ˣ) : Γ(X, O i)) * v i j =
      u i j * res₂ O i j (↑((c j)⁻¹ : Γ(X, O j)ˣ) : Γ(X, O j)) := by
  let a := res₁ O i j (c i : Γ(X, O i))
  let ai := res₁ O i j (↑((c i)⁻¹ : Γ(X, O i)ˣ) : Γ(X, O i))
  let b := res₂ O i j (c j : Γ(X, O j))
  let bi := res₂ O i j (↑((c j)⁻¹ : Γ(X, O j)ˣ) : Γ(X, O j))
  have ha : ai * a = 1 := by simp [a, ai, ← map_mul]
  have hb : b * bi = 1 := by simp [b, bi, ← map_mul]
  change ai * v i j = u i j * bi
  calc
    _ = ai * (v i j * b) * bi := by rw [mul_assoc, mul_assoc, hb, mul_one]
    _ = ai * (a * u i j) * bi := by rw [← h i j]
    _ = _ := by rw [← mul_assoc ai a, ha, one_mul]

private theorem changeFramesHom_inverse :
    (actualZariskiLineSectionRing_changeFramesHom O v u (fun i => (c i)⁻¹)
        (inverseFrameRelation O u v c h)).comp
      (actualZariskiLineSectionRing_changeFramesHom O u v c h) = RingHom.id _ := by
  apply DirectSum.ringHom_ext
  intro n a
  change actualZariskiLineSectionRing_changeFramesHom O v u (fun i => (c i)⁻¹)
      (inverseFrameRelation O u v c h)
      (actualZariskiLineSectionRing_changeFramesHom O u v c h (DirectSum.of Grade n a)) =
    DirectSum.of Grade n a
  rw [actualZariskiLineSectionRing_changeFramesHom_of,
    actualZariskiLineSectionRing_changeFramesHom_of]
  apply congrArg (DirectSum.of Grade n)
  apply Subtype.ext
  funext i
  change windowRestrict O i (↑((c i)⁻¹ : Γ(X, O i)ˣ) : Γ(X, O i)) ^ n *
    (windowRestrict O i (c i : Γ(X, O i)) ^ n * a.val i) = _
  rw [← mul_assoc, ← mul_pow, ← map_mul, Units.inv_mul, map_one, one_pow, one_mul]

/-- Changing the actual frames induces an actual graded ring isomorphism. -/
def actualZariskiLineSectionRing_changeFrames :
    actualZariskiLineSectionRing O u ≃+* actualZariskiLineSectionRing O v :=
  RingEquiv.ofRingHom (actualZariskiLineSectionRing_changeFramesHom O u v c h)
    (actualZariskiLineSectionRing_changeFramesHom O v u (fun i => (c i)⁻¹)
      (inverseFrameRelation O u v c h))
    (by
      have h' := changeFramesHom_inverse O v u (fun i => (c i)⁻¹)
        (inverseFrameRelation O u v c h)
      simpa only [inv_inv] using h')
    (changeFramesHom_inverse O u v c h)

/-- Changing the actual frames fixes every original degree-zero scalar. -/
theorem actualZariskiLineSectionRing_changeFrames_structureMap (r : Γ(X, ⊤)) :
    actualZariskiLineSectionRing_changeFrames O u v c h
        (actualZariskiLineSectionRing_structureMap O u r) =
      actualZariskiLineSectionRing_structureMap O v r := by
  change actualZariskiLineSectionRing_changeFramesHom O u v c h (DirectSum.of Grade 0 _) =
    DirectSum.of NewGrade 0 _
  rw [actualZariskiLineSectionRing_changeFramesHom_of]
  apply congrArg (DirectSum.of NewGrade 0)
  apply Subtype.ext
  funext i
  change windowRestrict O i (c i : Γ(X, O i)) ^ (0 : ℕ) *
      res (inf_le_left : window O i ≤ ⊤) r = res (inf_le_left : window O i ≤ ⊤) r
  rw [pow_zero, one_mul]


/-- Changing frames is an algebra comparison over the original global
structure sheaf. -/
def actualZariskiLineSectionRing_changeFramesAlgEquiv :
    actualZariskiLineSectionRing O u ≃ₐ[Γ(X, ⊤)] actualZariskiLineSectionRing O v where
  __ := actualZariskiLineSectionRing_changeFrames O u v c h
  commutes' := actualZariskiLineSectionRing_changeFrames_structureMap O u v c h

private theorem frameChange_mapHom_mem (n : ℕ) {x : actualZariskiLineSectionRing O u}
    (hx : x ∈ actualZariskiLineSectionRing_grade O u n) :
    actualZariskiLineSectionRing_changeFramesHom O u v c h x ∈
      actualZariskiLineSectionRing_grade O v n := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨actualZariskiLinePowerSections_changeFrames O u v c h n a,
    (actualZariskiLineSectionRing_changeFramesHom_of O u v c h n a).symm⟩

/-- The frame comparison and its inverse preserve the actual internal
homogeneous components. -/
theorem actualZariskiLineSectionRing_changeFrames_mem_grade (n : ℕ)
    (x : actualZariskiLineSectionRing O u) :
    actualZariskiLineSectionRing_changeFrames O u v c h x ∈
      actualZariskiLineSectionRing_grade O v n ↔ x ∈ actualZariskiLineSectionRing_grade O u n := by
  let e := actualZariskiLineSectionRing_changeFrames O u v c h
  refine ⟨fun hx => ?_, frameChange_mapHom_mem O u v c h n⟩
  have hy := frameChange_mapHom_mem O v u (fun i => (c i)⁻¹)
    (inverseFrameRelation O u v c h) n hx
  change e.symm (e x) ∈ actualZariskiLineSectionRing_grade O u n at hy
  rwa [e.symm_apply_apply] at hy

/-- Comparing actual frames yields the isomorphism of the projective
spectra of the original section ring. -/
def actualZariskiLineSectionProj_changeFrames :
    Proj (actualZariskiLineSectionRing_grade O u) ≅ Proj (actualZariskiLineSectionRing_grade O v) :=
  projectiveIsoOfDegreeAgreement (actualZariskiLineSectionRing_changeFrames O u v c h)
    (actualZariskiLineSectionRing_changeFrames_mem_grade O u v c h)

/-- The projective comparison respects the structural map to the
spectrum of the original global functions. -/
theorem actualZariskiLineSectionProj_changeFrames_over :
    (actualZariskiLineSectionProj_changeFrames O u v c h).hom ≫
      gradedProjToCoefficients (actualZariskiLineSectionRing_grade O v) =
    gradedProjToCoefficients (actualZariskiLineSectionRing_grade O u) :=
  gradedProjAlgebraEquiv_over (actualZariskiLineSectionRing_changeFramesAlgEquiv O u v c h)
    (actualZariskiLineSectionRing_changeFrames_mem_grade O u v c h)

end WP.AlgebraicGeometry
