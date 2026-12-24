import Papers.WP.Proof.AlgebraicGeometry.ActualTwoRationalPointsPinchCompletion

/-! The actual completion of a pinching respects the original maps on both retained branches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion

namespace WP.AlgebraicGeometry

variable {K B D : Type} [Field K] [CommRing B] [CommRing D] [Algebra K B] [Algebra K D]
    (F : B →ₐ[K] D) (f g : D →ₐ[K] K)

private abbrev R {S : Type} [CommRing S] [Algebra K S] (u v : S →ₐ[K] K) := u.equalizer v
private abbrev J {S : Type} [CommRing S] [Algebra K S] (u : S →ₐ[K] K) := RingHom.ker u.toRingHom
private abbrev m {S : Type} [CommRing S] [Algebra K S] (u v : S →ₐ[K] K) :=
  (J u ⊓ J v).comap (algebraMap (R u v) S)
private abbrev C {S : Type} [CommRing S] [Algebra K S] (u v : S →ₐ[K] K) :=
  AdicCompletion (m u v) (R u v)
private abbrev A {S : Type} [CommRing S] [Algebra K S] (u : S →ₐ[K] K) := AdicCompletion (J u) S

/-- The map of original pinching algebras is restriction of the map on normalized rings. -/
def actualTwoRationalPointsPinchMap : R (f.comp F) (g.comp F) →ₐ[K] R f g :=
  (F.comp (R (f.comp F) (g.comp F)).val).codRestrict (R f g) (fun x => x.property)

private theorem pinchMap_le :
    (m (f.comp F) (g.comp F)).map (actualTwoRationalPointsPinchMap F f g).toRingHom ≤ m f g := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  exact hx

private theorem branchMap_le (u : D →ₐ[K] K) : (J (u.comp F)).map F.toRingHom ≤ J u := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  exact hx

/-- The comparison on actual conductor completions induced by the original pinching map. -/
def actualTwoRationalPointsPinchCompletionMap : C (f.comp F) (g.comp F) →+* C f g :=
  adicCompletionMap_of_map_le (actualTwoRationalPointsPinchMap F f g).toRingHom
    (m (f.comp F) (g.comp F)) (m f g) (pinchMap_le F f g)

/-- The original normalized-ring map on the completion at a chosen retained branch. -/
def actualPinchBranchCompletionMap (u : D →ₐ[K] K) : A (u.comp F) →+* A u :=
  adicCompletionMap_of_map_le F.toRingHom (J (u.comp F)) (J u) (branchMap_le F u)

private theorem completedResidue_natural (u : D →ₐ[K] K) (x : A (u.comp F)) :
    actualPinchCompletedBranchResidue u (actualPinchBranchCompletionMap F u x) =
      actualPinchCompletedBranchResidue (u.comp F) x := by
  change actualPinchBranchResidue u 0
    (evalₐ (J u) 1 (adicCompletionMap_of_map_le F.toRingHom (J (u.comp F)) (J u)
      (branchMap_le F u) x)) = actualPinchBranchResidue (u.comp F) 0 (evalₐ (J (u.comp F)) 1 x)
  rw [adicCompletionMap_of_map_le_eval F.toRingHom (J (u.comp F)) (J u) (branchMap_le F u) 1]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ (J (u.comp F)) 1 x)
  rw [← hr, Ideal.quotientMap_mk]
  rfl

private abbrev leftMap {S : Type} [CommRing S] [Algebra K S] (u v : S →ₐ[K] K) : C u v →+* A u :=
  adicCompletionMap_of_map_le (algebraMap (R u v) S) (m u v) (J u)
    (Ideal.map_le_iff_le_comap.mpr (Ideal.comap_mono inf_le_left))

private abbrev rightMap {S : Type} [CommRing S] [Algebra K S] (u v : S →ₐ[K] K) : C u v →+* A v :=
  adicCompletionMap_of_map_le (algebraMap (R u v) S) (m u v) (J v)
    (Ideal.map_le_iff_le_comap.mpr (Ideal.comap_mono inf_le_right))

private theorem left_natural (x : C (f.comp F) (g.comp F)) :
    leftMap f g (actualTwoRationalPointsPinchCompletionMap F f g x) =
      actualPinchBranchCompletionMap F f (leftMap (f.comp F) (g.comp F) x) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  unfold actualTwoRationalPointsPinchCompletionMap actualPinchBranchCompletionMap
  simp only [leftMap, adicCompletionMap_of_map_le_eval]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ (m (f.comp F) (g.comp F)) n x)
  rw [← hr]
  simp only [Ideal.quotientMap_mk]
  rfl

private theorem right_natural (x : C (f.comp F) (g.comp F)) :
    rightMap f g (actualTwoRationalPointsPinchCompletionMap F f g x) =
      actualPinchBranchCompletionMap F g (rightMap (f.comp F) (g.comp F) x) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  unfold actualTwoRationalPointsPinchCompletionMap actualPinchBranchCompletionMap
  simp only [rightMap, adicCompletionMap_of_map_le_eval]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ (m (f.comp F) (g.comp F)) n x)
  rw [← hr]
  simp only [Ideal.quotientMap_mk]
  rfl

set_option maxRecDepth 4200 in
set_option maxHeartbeats 4300000 in
-- Compare and recover the two original branch coordinates independently, with matching residues.
/-- An original map of pinching algebras is an isomorphism on conductor completions
if it identifies the two original completed branches. -/
theorem actualTwoRationalPointsPinchCompletionMap_bijective
    (hOld : f.comp F ≠ g.comp F) (hNew : f ≠ g)
    (hf : Function.Bijective (actualPinchBranchCompletionMap F f))
    (hg : Function.Bijective (actualPinchBranchCompletionMap F g)) :
    Function.Bijective (actualTwoRationalPointsPinchCompletionMap F f g) := by
  let e := actualTwoRationalPointsPinchCompletionIso (f.comp F) (g.comp F) hOld
  let e' := actualTwoRationalPointsPinchCompletionIso f g hNew
  let T := actualTwoRationalPointsPinchCompletionMap F f g
  refine ⟨?_, ?_⟩
  · intro x y hxy
    apply e.injective
    apply Subtype.ext
    apply Prod.ext
    · change leftMap (f.comp F) (g.comp F) x = leftMap (f.comp F) (g.comp F) y
      apply hf.1
      rw [← left_natural, ← left_natural, hxy]
    · change rightMap (f.comp F) (g.comp F) x = rightMap (f.comp F) (g.comp F) y
      apply hg.1
      rw [← right_natural, ← right_natural, hxy]
  · intro y
    let b := e' y
    obtain ⟨l, hl⟩ := hf.2 b.val.1
    obtain ⟨r, hr⟩ := hg.2 b.val.2
    have hP : actualPinchCompletedBranchResidue (f.comp F) l =
        actualPinchCompletedBranchResidue (g.comp F) r := by
      rw [← completedResidue_natural F f l, ← completedResidue_natural F g r, hl, hr]
      exact b.property
    let x := e.symm ⟨(l, r), hP⟩
    have hxl : leftMap (f.comp F) (g.comp F) x = l :=
      congrArg (fun w => w.val.1) (e.apply_symm_apply ⟨(l, r), hP⟩)
    have hxr : rightMap (f.comp F) (g.comp F) x = r :=
      congrArg (fun w => w.val.2) (e.apply_symm_apply ⟨(l, r), hP⟩)
    refine ⟨x, e'.injective (Subtype.ext (Prod.ext ?_ ?_))⟩
    · change leftMap f g (T x) = b.val.1
      rw [left_natural, hxl, hl]
    · change rightMap f g (T x) = b.val.2
      rw [right_natural, hxr, hr]

end WP.AlgebraicGeometry
