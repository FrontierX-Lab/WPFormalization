import Papers.WP.Proof.Local.GenuineCutModuli.OriginalBoundedMulticurveRefinement
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalBoundedInheritedChamberCut

/-! Extend an actual ordered cut to a trivalent cut of the same surface,
retaining the supplied lifted axes themselves in their original order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.FN WP.V5.Local.MarkedReference WP.V5.Local.Statements
open WP.V5.GenuineChildCut WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut CompleteFiniteType MarkedCut
open WP.Geometry.HyperbolicCusps

set_option maxHeartbeats 1800000 in
-- Preserve the original axes across the dependent native class and cut data.
/-- Complete the nonempty original simple cut by actual pants, preserving
each supplied lift, its physical length and its precise based deck word. -/
theorem exists_actual_original_pants_completion
    (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n m : ℕ}
    (Q : PeripheralSystem Γ.val n) (a : Fin m → PSLAxis Γ.val)
    (ha : IsSimpleCut Γ.val a) [Nonempty (Fin m)] :
    let hf := actual_reference_native_finite_area Γ l
    let β := peripheralCuspClassEquiv Γ.val l Q
    ∃ (r : ℕ) (b : Fin r → PSLAxis Γ.val) (hb : IsSimpleCut Γ.val b)
      (j : Fin m ↪ Fin r), b ∘ j = a ∧
      let η := prescribedNativeTuple Γ.val l b
      let hη := prescribedNativeTuple_simple_disjoint Γ.val l b hb
      let D := cutData l.group η hη.1 hη.2.1 hη.2.2 hf β
      ∀ v, D.genus v = 0 ∧ D.boundaryCount v = 3 := by
  classical
  intro hf β
  let κ := prescribedNativeTuple Γ.val l a
  obtain ⟨hi, hs, hd⟩ := prescribedNativeTuple_simple_disjoint Γ.val l a ha
  let G := completeBorderedGeometry l.group hf
  have hStable : Stable G.genus n := by
    have ht := completeBorderedGeometry_stability l.group hf
    rw [ambient_cusps_eq l.group hf β] at ht
    exact ht
  have hDim := pantsDimension_cut_add (cutData l.group κ hi hs hd hf β) hStable
    (native_marked_vertex_stable l.group κ hi hs hd hf β)
    (cut_euler l.group κ hi hs hd hf β)
  change pantsDimension (completeBorderedGeometry l.group hf).genus n = _ at hDim
  let K := orderedCut l.group κ
  have hCard : K.card = m := by
    unfold K orderedCut
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
  have hNonempty : K.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty (Fin m)›
    exact ⟨κ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hS (c) (hc : c ∈ K) :
      InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
        (Ico 0 (Classes.length l.group c)) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    exact hs i
  have hD (c) (hc : c ∈ K) (d) (hd' : d ∈ K) (hne : c ≠ d) :
      Disjoint (Classes.trace l.group c) (Classes.trace l.group d) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd'
    exact hd i j (fun he => hne (congrArg κ he))
  let M := ∑ i : Fin m, Classes.length l.group (κ i)
  have hLen (c) (hc : c ∈ K) : Classes.length l.group c ≤ M := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.single_le_sum (fun j _ => (Classes.length_pos l.group (κ j)).le)
      (Finset.mem_univ i)
  obtain ⟨F, hInc, hF, hFS, hFD, _⟩ := exists_actual_bounded_pants_refinement l.group
    hf β K hNonempty hS hD M hLen (by rw [hCard]; omega)
  let e : Fin F.card ≃ F := (F.equivFin).symm
  let η (i : Fin F.card) : Classes.Primitive l.group := (e i).val
  let j : Fin m ↪ Fin F.card :=
    ⟨fun i => e.symm ⟨κ i, hInc (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩,
      fun _ _ he => hi (congrArg Subtype.val (e.symm.injective he))⟩
  have hηj (i : Fin m) : η (j i) = κ i := congrArg Subtype.val (e.apply_symm_apply _)
  let b₀ := nativeReferencePSLAxis Γ.val l ∘ η
  have hb₀ : IsSimpleCut Γ.val b₀ := nativeReferencePSLAxes_simple Γ.val l η
    (fun i => hFS _ (e i).property)
    (fun i j hij => hFD _ (e i).property _ (e j).property
      (fun h => hij (e.injective (Subtype.ext h))))
  let b := Function.extend j a b₀
  have hRead (i : Fin m) : b (j i) = a i := j.injective.extend_apply a b₀ i
  have hOutside (i : Fin F.card) (hi : i ∉ range j) : b i = b₀ i :=
    Function.extend_apply' a b₀ i hi
  have hη₀ : prescribedNativeTuple Γ.val l b₀ = η :=
    prescribedNativeTuple_nativeReferencePSLAxis Γ.val l η
  have hη (i : Fin F.card) : prescribedNativeTuple Γ.val l b i = η i := by
    by_cases h : i ∈ range j
    · obtain ⟨u, rfl⟩ := h
      rw [hηj]
      exact congrArg (fun A : PSLAxis Γ.val => prescribedNativeTuple Γ.val l (fun _ : Fin 1 => A) 0)
        (hRead u)
    · exact (congrArg (fun A : PSLAxis Γ.val =>
        prescribedNativeTuple Γ.val l (fun _ : Fin 1 => A) 0) (hOutside i h)).trans
          (congrFun hη₀ i)
  have hTrace (i : Fin F.card) : pslAxisTrace Γ.val (b i) = pslAxisTrace Γ.val (b₀ i) := by
    rw [← prescribedNativeTuple_trace Γ.val l b, ← prescribedNativeTuple_trace Γ.val l b₀,
      hη i, hη₀]
  have hb : IsSimpleCut Γ.val b := by
    constructor
    · intro i
      by_cases h : i ∈ range j
      · obtain ⟨u, rfl⟩ := h
        rw [hRead]
        exact ha.1 u
      · rw [hOutside i h]
        exact hb₀.1 i
    · intro i k hik
      rw [hTrace i, hTrace k]
      exact hb₀.2 i k hik
  let hB := prescribedNativeTuple_simple_disjoint Γ.val l b hb
  exact ⟨F.card, b, hb, j, funext hRead,
    actual_full_native_cut_trivalent l.group hf β
      (prescribedNativeTuple Γ.val l b) hB.1 hB.2.1 hB.2.2 hF⟩

end WP.V5.Stage1.DisjointCarriers
