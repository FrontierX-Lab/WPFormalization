import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMeasuredKernelFibreFaithfulness
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedCutTransportGroup

/-! On the true oriented stabilizer, exact intrinsic child restriction
has the complete lattice of physical period shifts as its kernel. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Function
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.CutTree WP.V5.BoundaryRelabelProposal

variable {R : CofiniteSurfaceGroup} {g n r : ℕ} {P : PeripheralSystem R.val n}
  (D : ReferencePants R P g) (C : MeasurablePhysicalFNCoordinates D (fun _ => 0))
  (Z : BorderedWP.ZeroSliceIdentification P) (M : GeometricMarkingGroup P)
  (B : BorderedWP.InversePrecompositionAction P (fun _ => 0) M)
  (j : Fin r ↪ Fin (pantsDimension g n))

local notation "Γ" => R.val
local notation "a" => fun i => D.axis (j i)
local notation "sides" => fun i => D.sides (j i)
local notation "V" => Vertex Γ a
local notation "W" i:max => orderedLiftedWall Γ a i 1
local notation "T" => referenceOrderedOrientedStabilizer M a
local notation "X" => BorderedWP.MarkedRepresentation P (fun _ => 0)
local notation "p" => mappingClassOf P M
local notation "x" ρ:max => (C.chart (BorderedWP.toMarkedClass ρ)).val
local notation "moved" k:max ρ:max =>
  (C.chart (BorderedWP.move P _ B ((k).val.val) (BorderedWP.toMarkedClass ρ))).val
local notation "shifted" m:max ρ:max =>
  ((x ρ).1,fun d => (x ρ).2 d + ∑ i : Fin r, if j i = d then (m i : ℝ)*(x ρ).1 (j i) else 0)

include Z in
/-- Every physical integer period vector is realized by an oriented
kernel marking. The shift determines that marking on any actual fibre. -/
theorem original_oriented_child_kernel_physical_periods
    {H : Type*} [Group H] (φ : T →* H) (i₀ : Fin r)
    (hNoncyc : ∀ v : V, ¬ IsCyclic (componentStabilizer Γ a v))
    (hKernel : ∀ (k : T) (f : M.geometricAut), p f = k.val.val →
      (φ k = 1 ↔ ∀ v : V, ∃ b : Deck Γ, ∀ d : Deck Γ, d • v = v → f.val d = b*d*b⁻¹)) :
    (∀ m : Fin r → ℤ, ∃ k : T, φ k = 1 ∧ ∀ ρ : X, moved k ρ = shifted m ρ) ∧
    ∀ k : T, φ k = 1 → ∃ m : Fin r → ℤ,
      (∀ ρ : X, moved k ρ = shifted m ρ) ∧
      ∀ l : T, φ l = 1 → ∀ ρ : X, moved l ρ = shifted m ρ → k = l := by
  classical
  have hS : IsSimpleCut Γ a := ⟨fun i => D.simple (j i),
    fun i k h => D.disjoint (j i) (j k) (j.injective.ne h)⟩
  obtain ⟨l,right,hE⟩ := exists_original_physical_kernel_directed_edges Γ a hS sides
  constructor
  · intro m
    obtain ⟨f,q,hq,_,hMove⟩ :=
      exists_original_measured_physical_period_marking D C Z M B j l right hE m
    have hFixed (i : Fin r) : (a i).deck • l i = l i := by
      have hWallMem : (a i).deck ∈ wallStabilizer Γ a (W i) := by
        rw [wallStabilizer_eq_primitive_zpowers Γ a (W i) i 1 rfl]
        simpa only [one_mul,inv_one,mul_one] using Subgroup.mem_zpowers (a i).deck
      exact wallStabilizer_fixes_chamber Γ a hS (W i) _ hWallMem (l i) (hE i).2.1
    have hWord (i : Fin r) : f.val (a i).deck = q (l i)*(a i).deck*(q (l i))⁻¹ :=
      hq (l i) _ (hFixed i)
    let k₀ : referenceOrderedTupleStabilizer M (fun i => (a i).deck) :=
      ⟨p f,(markingClassOf_mem_referenceOrderedTupleStabilizer M (fun i => (a i).deck) f).mpr
        (fun i => ⟨q (l i),Or.inl (hWord i)⟩)⟩
    have hFix : k₀ ∈ referenceOrderedOrientedStabilizer M a := by
      change (fun i => k₀.val • ConjClasses.mk (a i).deck) = fun i => ConjClasses.mk (a i).deck
      funext i
      change p f • ConjClasses.mk (a i).deck = _
      rw [markingClassOf_conjClass]
      exact ConjClasses.mk_eq_mk_iff_isConj.mpr ((isConj_iff.mpr ⟨q (l i),(hWord i).symm⟩).symm)
    let k : T := ⟨k₀,hFix⟩
    have hOne : φ k = 1 := (hKernel k f rfl).mpr (fun v => ⟨q v,hq v⟩)
    refine ⟨k⁻¹,by rw [map_inv,hOne,inv_one],fun ρ => ?_⟩
    change (C.chart (BorderedWP.move P _ B (p f)⁻¹ (BorderedWP.toMarkedClass ρ))).val = _
    rw [←map_inv]
    exact hMove ρ
  · intro k hk
    obtain ⟨f,hf,_⟩ := exists_original_oriented_cut_based_representative P M a k⁻¹
    have hOne : φ k⁻¹ = 1 := by rw [map_inv,hk,inv_one]
    have hf' := (hKernel k⁻¹ f hf).mp hOne
    have hfInv : p f⁻¹ = k.val.val := by
      rw [map_inv,hf]
      change (k.val.val⁻¹)⁻¹ = k.val.val
      exact inv_inv _
    obtain ⟨m,hm⟩ := exists_original_measured_inner_kernel_translation D C Z M B j i₀ hNoncyc f hf'
    have hAction (ρ : X) : moved k ρ = shifted m ρ := by
      rw [←hfInv]
      exact hm ρ
    refine ⟨m,hAction,fun e he ρ hAt => ?_⟩
    obtain ⟨b,hb,_⟩ := exists_original_oriented_cut_based_representative P M a e⁻¹
    have hOne' : φ e⁻¹ = 1 := by rw [map_inv,he,inv_one]
    have hb' := (hKernel e⁻¹ b hb).mp hOne'
    have hbInv : p b⁻¹ = e.val.val := by
      rw [map_inv,hb]
      change (e.val.val⁻¹)⁻¹ = e.val.val
      exact inv_inv _
    have hSame : (C.chart (BorderedWP.move P _ B (p f⁻¹) (BorderedWP.toMarkedClass ρ))).val =
        (C.chart (BorderedWP.move P _ B (p b⁻¹) (BorderedWP.toMarkedClass ρ))).val := by
      rw [hfInv,hbInv]
      exact (hAction ρ).trans hAt.symm
    have hClass := original_inner_kernel_classes_equal_of_same_measured_point D C Z M B j
      i₀ hNoncyc f b hf' hb' ρ hSame
    apply Subtype.ext
    apply Subtype.ext
    exact inv_injective (hf.symm.trans (hClass.trans hb))

end WP.V5.GenuineChildCut
