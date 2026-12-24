import Papers.WP.Proof.Geometry.FiniteReflectionChamberDeck
import Papers.WP.Proof.Geometry.EvenReflectionWordPresentation

/-! Free markings of the actual orientation-preserving deck group of a
finite disjoint reflection chamber. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Topology
open Set

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open Axial

private theorem bottom_chamber_invariant (C : Set ℍ) : Invariant (⊥ : Subgroup SL(2, ℝ)) C := by
  intro g z hz
  have h : g = 1 := Subtype.ext (Subgroup.mem_bot.mp g.property)
  simpa [h] using hz

private theorem wallWord_det (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C)
    (l : List (BoundaryWall C)) :
    (wallWord C o ho l).det = (-1 : ℝˣ) ^ l.length := by
  induction l with
  | nil => simp [wallWord]
  | cons i l ih =>
      change (wallReflection C o ho i * wallWord C o ho l).det = _
      rw [map_mul, ih, wallReflection, reflectionLift_det, List.length_cons, pow_succ']

private theorem finiteReflectionChamber_word_ne_one {ι : Type*} [Finite ι]
    (P : ι → SL(2, ℝ))
    (hDisjoint : Pairwise fun i j =>
      Disjoint {z : ℍ | ((P i)⁻¹ • z).re ≤ 0} {z : ℍ | ((P j)⁻¹ • z).re ≤ 0})
    (o : ℍ) (ho : ∀ i, 0 < ((P i)⁻¹ • o).re)
    (i : ι) (l : List ι) (hChain : (i :: l).IsChain (· ≠ ·)) :
    ((i :: l).map (reflectionLift ∘ P)).prod ≠ 1 := by
  let C := finiteReflectionChamber P
  let W := finiteReflectionChamberWall P hDisjoint
  have hmem := mem_interior_finiteReflectionChamber P o ho
  have hReal : (W i :: l.map W).IsChain (· ≠ ·) :=
    List.isChain_map_of_isChain W
      (fun _ _ hne => fun he => hne (finiteReflectionChamberWall_injective P hDisjoint he)) hChain
  have hWord := wallWord_not_mem_domain C (isClosed_finiteReflectionChamber P)
    (geodesicallyConvex_finiteReflectionChamber P)
    (locallyGeodesicBoundary_finiteReflectionChamber P hDisjoint)
    o hmem (W i) (l.map W) hReal o hmem
  have hProd : wallWord C o hmem (W i :: l.map W) = ((i :: l).map (reflectionLift ∘ P)).prod := by
    change ((((i :: l).map W).map (wallReflection C o hmem)).prod) = _
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    exact finiteReflectionChamberWall_reflection P hDisjoint o ho j
  intro he
  rw [hProd, he, one_smul] at hWord
  exact hWord (interior_subset hmem)

/-- With one mirror distinguished, the products of the other mirrors
with it are a free basis of the actual determinant-one deck group. -/
theorem finiteReflectionChamberEvenGroup_marking {α : Type*} [Finite α]
    (P : Option α → SL(2, ℝ))
    (hDisjoint : Pairwise fun i j =>
      Disjoint {z : ℍ | ((P i)⁻¹ • z).re ≤ 0} {z : ℍ | ((P j)⁻¹ • z).re ≤ 0})
    (o : ℍ) (ho : ∀ i, 0 < ((P i)⁻¹ • o).re)
    (A : α → SL(2, ℝ))
    (hA : ∀ a, Matrix.SpecialLinearGroup.mapGL ℝ (A a) =
      reflectionLift (P (some a)) * reflectionLift (P none)) :
    ∃ f : FreeGroup α ≃* finiteReflectionChamberEvenGroup P o ho,
      ∀ a, (f (FreeGroup.of a)).val = A a := by
  classical
  let C := finiteReflectionChamber P
  let Γ := finiteReflectionChamberEvenGroup P o ho
  let W := finiteReflectionChamberWall P hDisjoint
  let M := reflectionLift ∘ P
  have hmem := mem_interior_finiteReflectionChamber P o ho
  have hΓA (a : α) : A a ∈ Γ :=
    finiteReflectionChamberEvenGroup_original P hDisjoint o ho (some a) none (A a) (hA a)
  let f : FreeGroup α →* Γ := FreeGroup.lift (fun a => ⟨A a, hΓA a⟩)
  let F := (Matrix.SpecialLinearGroup.mapGL ℝ).comp (Γ.subtype.comp f)
  have hF (g : FreeGroup α) : F g = FreeGroup.lift (fun a => M (some a) * M none) g :=
    FreeGroup.lift_unique F (fun a => by
      change Matrix.SpecialLinearGroup.mapGL ℝ
        ((FreeGroup.lift (fun a => (⟨A a, hΓA a⟩ : Γ)) (FreeGroup.of a)).val) = _
      rw [FreeGroup.lift_apply_of]
      exact hA a)
  have hSquare (i : Option α) : M i * M i = 1 := reflectionLift_sq (P i)
  have hInjF := reflectionEvenLift_injective M hSquare
    (finiteReflectionChamber_word_ne_one P hDisjoint o ho)
  have hInj : Function.Injective f := by
    intro g h he
    apply hInjF
    rw [← hF g, ← hF h]
    exact congrArg (fun (δ : Γ) => Matrix.SpecialLinearGroup.mapGL ℝ δ.val) he
  have hSurj : Function.Surjective f := by
    intro γ
    let B : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ.val
    have hB : B ∈ wallGeneratedGroup ⊥ C o hmem := γ.property
    obtain ⟨l, δ, _, hB⟩ := wallGenerated_normal_form ⊥ C (bottom_chamber_invariant C)
      (geodesicallyConvex_finiteReflectionChamber P) o hmem B hB
    have hδ : δ = 1 := Subtype.ext (Subgroup.mem_bot.mp δ.property)
    have hM : B = wallWord C o hmem l := by
      simpa [hδ] using hB
    have hDet : (-1 : ℝˣ) ^ l.length = 1 := by
      rw [← wallWord_det C o hmem l, ← hM]
      exact Matrix.SpecialLinearGroup.det_mapGL γ.val
    have hEven : Even l.length :=
      (neg_one_pow_eq_one_iff_even (show (-1 : ℝ) ≠ 1 by norm_num)).mp (by
        exact congrArg Units.val hDet)
    choose invW hInvW using finiteReflectionChamberWall_surjective P hDisjoint
    let u := l.map invW
    have hU : Even u.length := by simpa [u] using hEven
    have hProd : (u.map M).prod = wallWord C o hmem l := by
      change (((l.map invW).map M).prod) = (l.map (wallReflection C o hmem)).prod
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro K _
      change reflectionLift (P (invW K)) = wallReflection C o hmem K
      calc
        _ = wallReflection C o hmem (W (invW K)) :=
          (finiteReflectionChamberWall_reflection P hDisjoint o ho (invW K)).symm
        _ = _ := congrArg (wallReflection C o hmem) (hInvW K)
    obtain ⟨g, hg⟩ := reflectionEvenLift_contains_even_word M hSquare u hU
    have he : F g = B := by rw [hF g, hg, hProd, ← hM]
    exact ⟨g, Subtype.ext (Matrix.SpecialLinearGroup.mapGL_injective (S := ℝ) he)⟩
  refine ⟨MulEquiv.ofBijective f ⟨hInj, hSurj⟩, fun a => ?_⟩
  change (f (FreeGroup.of a)).val = A a
  exact congrArg Subtype.val FreeGroup.lift_apply_of

end WP.Geometry.HyperbolicModel.ConvexDomain
