import Papers.WP.Proof.Local.GenuineCutModuli.ActualPositiveKernel
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedCutTransportGroup
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAdaptedCutAxisCompatibility
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAdaptedPhysicalInternalWaist

/-! The oriented kernel for a fixed nonnegative vector of external lengths. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.CutTree
open WP.V5.BoundaryRelabelProposal

variable {R : CofiniteSurfaceGroup} {g n r : ℕ} {P : PeripheralSystem R.val n}
  (D : ReferencePants R P g)
  (C₀ : MeasurablePhysicalFNCoordinates D (fun _ => 0))
  {L : Fin n → ℝ} (C : MeasurablePhysicalFNCoordinates D L)
  (Z : BorderedWP.ZeroSliceIdentification P) (M : GeometricMarkingGroup P)
  (B₀ : BorderedWP.InversePrecompositionAction P (fun _ => 0) M)
  (B : BorderedWP.InversePrecompositionAction P L M)
  (j : Fin r ↪ Fin (pantsDimension g n))

local notation "Γ" => R.val
local notation "a" => fun i => D.axis (j i)
local notation "sides" => fun i => D.sides (j i)
local notation "V" => Vertex Γ a
local notation "W" i:max => orderedLiftedWall Γ a i 1
local notation "T" => BorderedWP.MarkedRepresentation P L
local notation "p" => mappingClassOf P M
local notation "moved" f:max ρ:max =>
  (C.chart (BorderedWP.move P _ B (p f⁻¹) (BorderedWP.toMarkedClass ρ))).val

set_option maxHeartbeats 1500000 in
-- Comparing actual actions expands chart, subgroup and quotient coercions.
include Z C₀ B₀ in
private theorem positive_inner_kernel_measured_action_of_directed_periods
    (l right : Fin r → V) (i₀ : Fin r)
    (hEdges : ∀ i, l i ≠ right i ∧
      (W i).val ⊆ frontier (componentRegion Γ a (l i)) ∧
      (W i).val ⊆ frontier (componentRegion Γ a (right i)) ∧
      original_singleton_cut_collapse Γ a i (l i) =
        actualSingleCutComponentEquiv Γ (D.axis (j i)) (D.sides (j i)).left ∧
      original_singleton_cut_collapse Γ a i (right i) =
        actualSingleCutComponentEquiv Γ (D.axis (j i)) (D.sides (j i)).right)
    (hNoncyc : ∀ v : V, ¬ IsCyclic (componentStabilizer Γ a v))
    (f : M.geometricAut) (q : V → Deck Γ)
    (hf : ∀ v (d : Deck Γ), d • v = v → f.val d = q v*d*(q v)⁻¹)
    (m : Fin r → ℤ) (hm : ∀ i, (q (l i))⁻¹*q (right i) = (D.axis (j i)).deck^(m i))
    (ρ : T) : moved f ρ =
      let x := (C.chart (BorderedWP.toMarkedClass ρ)).val
      (x.1,fun k => x.2 k + ∑ i : Fin r, if j i = k then (m i : ℝ)*x.1 (j i) else 0) := by
  have hS : IsSimpleCut Γ a := ⟨fun i => D.simple (j i),
    fun i k h => D.disjoint (j i) (j k) (j.injective.ne h)⟩
  have hWall (i : Fin r) : l i ≠ right i ∧
      (W i).val ⊆ frontier (componentRegion Γ a (l i)) ∧
      (W i).val ⊆ frontier (componentRegion Γ a (right i)) :=
    ⟨(hEdges i).1,(hEdges i).2.1,(hEdges i).2.2.1⟩
  obtain ⟨k,w,hw,hk,hMove⟩ :=
    exists_positive_measured_physical_period_marking D C₀ C Z M B₀ B j l right hEdges m
  obtain ⟨b,hb⟩ := original_cut_kernel_conjugate_of_physical_weights Γ a hS hNoncyc l right hWall
    f.val k.val q w hf hw (fun i => (hm i).trans (hk i).symm) (l i₀)
  let I : M.geometricAut := ⟨MulAut.conj b,M.all_inner b⟩
  have hI : I ∈ M.inner := (M.inner_mem I).mpr ⟨b,rfl⟩
  let : M.inner.Normal := M.inner_normal
  have hOne : p I = 1 := (QuotientGroup.eq_one_iff _).mpr hI
  have hF : f = I*k := Subtype.ext (MulEquiv.ext hb)
  have hClass : p f = p k := by rw [hF,map_mul,hOne,one_mul]
  rw [show p f⁻¹ = p k⁻¹ by rw [map_inv,map_inv,hClass]]
  exact hMove ρ

set_option maxHeartbeats 1500000 in
-- Comparing actual actions expands chart, subgroup and quotient coercions.
include Z C₀ B₀ in
/-- Two original markings with trivial child action give the same original
mapping class if their measured shifts agree at one actual marked point. -/
theorem positive_inner_kernel_classes_equal_of_same_measured_point
    (i₀ : Fin r) (hNoncyc : ∀ v : V, ¬ IsCyclic (componentStabilizer Γ a v))
    (f k : M.geometricAut)
    (hf : ∀ v : V, ∃ b : Deck Γ, ∀ d : Deck Γ, d • v = v → f.val d = b*d*b⁻¹)
    (hk : ∀ v : V, ∃ b : Deck Γ, ∀ d : Deck Γ, d • v = v → k.val d = b*d*b⁻¹)
    (ρ : T) (he : moved f ρ = moved k ρ) : p f = p k := by
  classical
  have hS : IsSimpleCut Γ a := ⟨fun i => D.simple (j i),
    fun i e h => D.disjoint (j i) (j e) (j.injective.ne h)⟩
  choose q hq using hf
  choose w hw using hk
  obtain ⟨l,right,hEdges⟩ := exists_original_physical_kernel_directed_edges Γ a hS sides
  have hWall (i : Fin r) : l i ≠ right i ∧
      (W i).val ⊆ frontier (componentRegion Γ a (l i)) ∧
      (W i).val ⊆ frontier (componentRegion Γ a (right i)) :=
    ⟨(hEdges i).1,(hEdges i).2.1,(hEdges i).2.2.1⟩
  obtain ⟨m,hm⟩ :=
    exists_original_physical_cut_kernel_periods Γ a hS hNoncyc l right hWall f.val q hq
  obtain ⟨z,hz⟩ :=
    exists_original_physical_cut_kernel_periods Γ a hS hNoncyc l right hWall k.val w hw
  have hCoord := (positive_inner_kernel_measured_action_of_directed_periods D C₀ C Z M B₀ B j
    l right i₀ hEdges hNoncyc f q hq m hm ρ).symm.trans (he.trans
      (positive_inner_kernel_measured_action_of_directed_periods D C₀ C Z M B₀ B j
        l right i₀ hEdges hNoncyc k w hw z hz ρ))
  let x := C.chart (BorderedWP.toMarkedClass ρ)
  have hSum (u : Fin r → ℤ) (i : Fin r) :
      (∑ d : Fin r, if j d = j i then (u d : ℝ)*x.val.1 (j d) else 0) =
        (u i : ℝ)* x.val.1 (j i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro d _ hd
      rw [ite_eq_right (j.injective.ne hd)]
    · simp
  have hPowers (i : Fin r) : m i = z i := by
    have hTw := congrArg (fun y : FNCoordinateSpace g n => y.2 (j i)) hCoord
    change x.val.2 (j i) + (∑ d : Fin r, if j d = j i then (m d : ℝ)*x.val.1 (j d) else 0) =
      x.val.2 (j i) + (∑ d : Fin r, if j d = j i then (z d : ℝ)*x.val.1 (j d) else 0) at hTw
    rw [hSum,hSum] at hTw
    exact_mod_cast (mul_right_cancel₀ (ne_of_gt (x.property (j i))) (add_left_cancel hTw))
  obtain ⟨b,hb⟩ := original_cut_kernel_conjugate_of_physical_weights Γ a hS hNoncyc l right hWall
    f.val k.val q w hq hw (fun i => by rw [hm i,hz i,hPowers i]) (l i₀)
  let I : M.geometricAut := ⟨MulAut.conj b,M.all_inner b⟩
  have hI : I ∈ M.inner := (M.inner_mem I).mpr ⟨b,rfl⟩
  let : M.inner.Normal := M.inner_normal
  have hOne : p I = 1 := (QuotientGroup.eq_one_iff _).mpr hI
  have hF : f = I*k := Subtype.ext (MulEquiv.ext hb)
  rw [hF,map_mul,hOne,one_mul]

end WP.V5.GenuineChildCut

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.CutTree
open WP.V5.BoundaryRelabelProposal

variable {R : CofiniteSurfaceGroup} {g n r : ℕ} {P : PeripheralSystem R.val n}
  (D : ReferencePants R P g)
  (C₀ : MeasurablePhysicalFNCoordinates D (fun _ => 0))
  {L : Fin n → ℝ} (C : MeasurablePhysicalFNCoordinates D L)
  (Z : BorderedWP.ZeroSliceIdentification P) (M : GeometricMarkingGroup P)
  (B₀ : BorderedWP.InversePrecompositionAction P (fun _ => 0) M)
  (B : BorderedWP.InversePrecompositionAction P L M)
  (j : Fin r ↪ Fin (pantsDimension g n))

local notation "Γ" => R.val
local notation "a" => fun i => D.axis (j i)
local notation "sides" => fun i => D.sides (j i)
local notation "V" => Vertex Γ a
local notation "W" i:max => orderedLiftedWall Γ a i 1
local notation "T" => referenceOrderedOrientedStabilizer M a
local notation "X" => BorderedWP.MarkedRepresentation P L
local notation "p" => mappingClassOf P M
local notation "x" ρ:max => (C.chart (BorderedWP.toMarkedClass ρ)).val
local notation "moved" k:max ρ:max =>
  (C.chart (BorderedWP.move P _ B ((k).val.val) (BorderedWP.toMarkedClass ρ))).val
local notation "shifted" m:max ρ:max =>
  ((x ρ).1,fun d => (x ρ).2 d + ∑ i : Fin r, if j i = d then (m i : ℝ)*(x ρ).1 (j i) else 0)

set_option maxHeartbeats 1500000 in
-- Comparing actual actions expands chart, subgroup and quotient coercions.
include Z C₀ B₀ in
/-- Every physical integer period vector is realized by an oriented
kernel marking. The shift determines that marking on any actual fibre. -/
theorem positive_oriented_child_kernel_physical_periods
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
      exists_positive_measured_physical_period_marking D C₀ C Z M B₀ B j l right hE m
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
    obtain ⟨m,hm⟩ :=
      exists_positive_measured_inner_kernel_translation D C₀ C Z M B₀ B j i₀ hNoncyc f hf'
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
    have hClass := positive_inner_kernel_classes_equal_of_same_measured_point D C₀ C Z M B₀ B j
      i₀ hNoncyc f b hf' hb' ρ hSame
    apply Subtype.ext
    apply Subtype.ext
    exact inv_injective (hf.symm.trans (hClass.trans hb))

end WP.V5.GenuineChildCut

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.WordMinimum WP.V5.Local.CutTree WP.V5.Local.MarkedReference
open WP.V5.BoundaryRelabelProposal WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut

variable {R : CofiniteSurfaceGroup} {g n r : ℕ} {P : PeripheralSystem R.val n}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (E : ReferencePants R P g)
  (C₀ : MeasurablePhysicalFNCoordinates E (fun _ => 0))
  {L : Fin n → ℝ} (C : MeasurablePhysicalFNCoordinates E L)
  (Z : BorderedWP.ZeroSliceIdentification P) (Aut : GeometricMarkingGroup P)
  (B₀ : BorderedWP.InversePrecompositionAction P (fun _ => 0) Aut)
  (B : BorderedWP.InversePrecompositionAction P L Aut)
  (j : Fin r ↪ Fin (pantsDimension g n))

local notation "Γ" => R.val
local notation "F" => actualReferencePantsCut R l P E
local notation "a" => fun i => E.axis (j i)
local notation "b" => nativeReferencePSLAxis Γ l ∘ ((F).classes ∘ j)
local notation "T" => referenceOrderedOrientedStabilizer Aut a
local notation "N" => referenceOrderedOrientedStabilizer Aut b
local notation "M" => BorderedWP.MarkedRepresentation P L
local notation "x" ρ:max => (C.chart (BorderedWP.toMarkedClass ρ)).val
local notation "moved" k:max ρ:max =>
  (C.chart (BorderedWP.move P _ B ((k).val.val) (BorderedWP.toMarkedClass ρ))).val
local notation "shifted" m:max ρ:max =>
  ((x ρ).1,fun d => (x ρ).2 d + ∑ i : Fin r, if j i = d then (m i : ℝ)*(x ρ).1 (j i) else 0)

set_option maxHeartbeats 1500000 in
-- Comparing actual actions expands chart, subgroup and quotient coercions.
include Z C₀ B₀ in
/-- The actual physical oriented stabilizer represents exactly the
original child kernel and realizes its independent integer periods. -/
theorem exists_positive_adapted_ambient_kernel_periods {H : Type*} [Group H]
    (φ : N →* H) (i₀ : Fin r)
    (hNoncyc : ∀ v : Vertex Γ b, ¬IsCyclic (CutTree.componentStabilizer Γ b v))
    (hKernel : ∀ (k : N) (f : Aut.geometricAut), mappingClassOf P Aut f = k.val.val →
      (φ k = 1 ↔ ∀ v : Vertex Γ b, ∃ d : Deck Γ, ∀ w : Deck Γ, w • v = v → f.val w = d*w*d⁻¹)) :
    ∃ e : T ≃* N, (∀ k, (e k).val.val = k.val.val) ∧
      (∀ m : Fin r → ℤ, ∃ k : T, φ (e k) = 1 ∧ ∀ ρ : M, moved k ρ = shifted m ρ) ∧
      ∀ k : T, φ (e k) = 1 → ∃ m : Fin r → ℤ,
        (∀ ρ : M, moved k ρ = shifted m ρ) ∧
        ∀ l : T, φ (e l) = 1 → ∀ ρ : M, moved l ρ = shifted m ρ → k = l := by
  have hWords (i : Fin r) : pslConjugateOrInverse (a i).deck (b i).deck :=
    original_adapted_physical_word_eq_native R P l E (j i)
  obtain ⟨e,he⟩ := original_ordered_oriented_stabilizers_equiv_of_signed_words Aut a b hWords
  obtain ⟨v,hv⟩ := original_adapted_native_cut_chamber_compatibility R l P E j
  have hNon (u : Vertex Γ a) : ¬IsCyclic (CutTree.componentStabilizer Γ a u) := by
    rw [(hv u).2]
    exact hNoncyc (v u)
  have hOpen : CutTree.cutOpen Γ a = CutTree.cutOpen Γ b := by
    have h₁ := prescribedNativeTuple_cutOpen Γ l a
    have h₂ := prescribedNativeTuple_cutOpen Γ l b
    rw [original_adapted_prescribed_native_tuple R l P E j] at h₁
    rw [prescribedNativeTuple_nativeReferencePSLAxis Γ l ((F).classes ∘ j)] at h₂
    exact h₁.symm.trans h₂
  let ψ := φ.comp e.toMonoidHom
  have hK (k : T) (f : Aut.geometricAut) (hk : mappingClassOf P Aut f = k.val.val) :
      ψ k = 1 ↔ ∀ u : Vertex Γ a, ∃ d : Deck Γ, ∀ w : Deck Γ, w • u = u → f.val w = d*w*d⁻¹ := by
    exact (hKernel (e k) f (hk.trans (he k).symm)).trans
      (original_chamberwise_inner_iff_of_equal_open_cut Γ a b hOpen f.val).symm
  exact ⟨e,he,positive_oriented_child_kernel_physical_periods E C₀ C Z Aut B₀ B j ψ i₀ hNon hK⟩

end WP.V5.GenuineChildCut
