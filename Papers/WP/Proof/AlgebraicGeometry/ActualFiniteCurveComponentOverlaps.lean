import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionComponentCount
import Papers.WP.Proof.Geometry.ActualPointedPrestableConicBaseChange
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Topology.KrullDimension

/-! The actual overlap locus of irreducible components of a prestable
geometric curve is a finite set of closed points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem irreducible_closed_subcomponent_subsingleton {T : Type*} [TopologicalSpace T]
    [T0Space T] (hd : topologicalKrullDim T = 1) {A Z : Set T}
    (hAc : IsClosed A) (hAi : IsIrreducible A) (hZc : IsClosed Z) (hZi : IsIrreducible Z)
    (hAZ : A ⊂ Z) : A.Subsingleton := by
  intro x hx y hy
  have hxA : closure ({x} : Set T) ⊆ A :=
    closure_minimal (Set.singleton_subset_iff.mpr hx) hAc
  have hyA : closure ({y} : Set T) ⊆ A :=
    closure_minimal (Set.singleton_subset_iff.mpr hy) hAc
  have hEq (z : T) : closure ({z} : Set T) ⊆ A → closure ({z} : Set T) = A := by
    intro hz
    by_contra hNe
    let B : IrreducibleCloseds T :=
      ⟨closure {z},isIrreducible_singleton.closure,isClosed_closure⟩
    let C : IrreducibleCloseds T := ⟨A,hAi,hAc⟩
    let D : IrreducibleCloseds T := ⟨Z,hZi,hZc⟩
    have hBC : B < C := lt_of_le_of_ne hz (fun h => hNe (congrArg (fun x : IrreducibleCloseds T =>
      (x : Set T)) h))
    have hCD : C < D := hAZ
    let p₀ : LTSeries (IrreducibleCloseds T) := RelSeries.singleton _ B
    let p : LTSeries (IrreducibleCloseds T) :=
      (p₀.snoc C hBC).snoc D (by simpa using hCD)
    have h := p.length_le_krullDim
    change (p.length : WithBot ℕ∞) ≤ topologicalKrullDim T at h
    rw [hd] at h
    simp [p,p₀] at h
  exact (show IsGenericPoint x A from hEq x hxA).eq (show IsGenericPoint y A from hEq y hyA)

private theorem curve_component_intersection {T : Type*} [TopologicalSpace T] [T0Space T]
    [NoetherianSpace T] (hd : topologicalKrullDim T = 1)
    {Z W : Set T} (hZ : Z ∈ irreducibleComponents T) (hW : W ∈ irreducibleComponents T)
    (hZW : Z ≠ W) : (Z ∩ W).Finite ∧ ∀ x ∈ Z ∩ W, IsClosed ({x} : Set T) := by
  have hZc := isClosed_of_mem_irreducibleComponents Z hZ
  obtain ⟨S,hS,hSc,hSi,hEq⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    (hZc.inter (isClosed_of_mem_irreducibleComponents W hW))
  have hSingle (A : Set T) (hA : A ∈ S) : A.Subsingleton := by
    have hSub : A ⊆ Z ∩ W := hEq ▸ Set.subset_sUnion_of_mem hA
    have hProper : A ⊂ Z := by
      refine lt_of_le_of_ne (hSub.trans Set.inter_subset_left) ?_
      intro h
      have hSubZW : Z ⊆ W := h ▸ (hSub.trans Set.inter_subset_right)
      exact hZW (Set.Subset.antisymm hSubZW (hZ.2 hW.1 hSubZW))
    exact irreducible_closed_subcomponent_subsingleton hd (hSc A hA) (hSi A hA)
      hZc hZ.1 hProper
  refine ⟨hEq ▸ hS.sUnion (fun A ha => (hSingle A ha).finite), ?_⟩
  rw [hEq]
  intro x hx
  obtain ⟨A,hA,hxA⟩ := hx
  have hxEq : A = {x} := Set.Subset.antisymm (fun y hy => hSingle A hA hy hxA)
    (Set.singleton_subset_iff.mpr hxA)
  exact hxEq ▸ hSc A hA

/-- Both finiteness claims and literal closedness of each overlap point
hold for the actual structure morphism of every prestable field fibre. -/
theorem actual_prestable_fibre_finite_componentOverlaps {K : Type} [Field K]
    {X : Scheme.{0}} {g : ℕ} {q : X ⟶ Spec (CommRingCat.of K)}
    (h : PrestableFieldFibre q g) :
    Finite (IrreducibleComponent X) ∧ (irreducibleComponentOverlap X).Finite ∧
      ∀ x ∈ irreducibleComponentOverlap X, IsClosed ({x} : Set ↥X) := by
  let : IsProper q := h.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  let hFinite : Finite (IrreducibleComponent X) :=
    (NoetherianSpace.finite_irreducibleComponents (α := ↥X)).to_subtype
  let C := IrreducibleComponent X
  let I := {p : C × C // p.1 ≠ p.2}
  let W (p : I) : Set ↥X := p.val.1.val ∩ p.val.2.val
  have hPiece (p : I) : (W p).Finite ∧ ∀ x ∈ W p, IsClosed ({x} : Set ↥X) :=
    curve_component_intersection h.dimension p.val.1.property p.val.2.property
      (Subtype.val_injective.ne p.property)
  have hUnion : irreducibleComponentOverlap X = ⋃ p, W p := by
    ext x
    constructor
    · rintro ⟨A,B,hAB,hA,hB⟩
      exact Set.mem_iUnion.mpr ⟨⟨(A,B),hAB⟩,hA,hB⟩
    · intro hx
      obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hx
      exact ⟨p.val.1,p.val.2,p.property,hp.1,hp.2⟩
  refine ⟨hFinite, hUnion ▸ Set.finite_iUnion (fun p => (hPiece p).1),?_⟩
  rw [hUnion]
  intro x hx
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hx
  exact (hPiece p).2 x hp

end WP.AlgebraicGeometry.MarkedCurves
