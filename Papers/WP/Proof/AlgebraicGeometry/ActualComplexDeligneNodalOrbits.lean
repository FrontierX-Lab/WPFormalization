import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNodalUnique
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFlattenFinite

/-! Finiteness of the orbits above the nodes after deleting the last added mark. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Projection

open Fibre Tail

local notation "o" => IsLocalRing.closedPoint ℂ

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P) (R : P.Pairs) (B : Q.Pairs)
    {C : StableMarkedCurveFamily k g n}

theorem finite_nodal_fibre (hC : PrestableFieldFibre C.prestable.projection g)
    (V : Set Q.Orbits)
    (h : ∀ z : V, ∃ (A : Lift hr C) (w : Q.Objects),
      ¬ SmoothAt C.prestable.projection (A.point o) ∧ Q.orbit w = z.val ∧
        Q.objectCurve w = A.source) : V.Finite := by
  choose A w hn hw he using h
  let q := C.prestable.projection
  have : IsProper q := C.prestable.proper
  have := noetherian C
  have := chart_reduced C
  let U := {x | ¬ SmoothAt q x}
  have hu : U.Finite := by
    have := actualNodalSingularScheme_finite q hC.nodal hC.dimension.le
    unfold U
    rw [← actualNodalSingularι_range]
    exact Set.finite_range _
  let f : V → U := fun z => ⟨(A z).point o, hn z⟩
  have hi : Function.Injective f := by
    intro a b ha
    have hp : (A a).point = (A b).point :=
      ext_of_apply_closedPoint_eq q (A a).section_eq (A b).section_eq (congrArg Subtype.val ha)
    obtain ⟨u, _, _⟩ := (A a).nodal_unique (A b) hC.nodal (hn a) hp
    apply Subtype.ext
    rw [← hw, ← hw, Q.orbit_eq, he, he]
    exact ⟨u⟩
  have := hu.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective _ hi)

theorem fixed_change (i : Index Z) {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (a : P.curve (F.onIndex i) (F.onChart i y) ⟶ C) :
    (F.fixed i hy a).point = (F.fixed i hy (𝟙 _)).point ≫ a.iso.hom := by
  let m := (Q.curve i y).prestable.marks 0
  let c := (F.fixed i hy a).c
  let b := (F.contracted i hy).iso.hom
  change m ≫ c ≫ b ≫ a.iso.hom = (m ≫ c ≫ b ≫ 𝟙 _) ≫ a.iso.hom
  erw [Category.comp_id, Category.assoc, Category.assoc]

theorem fixed_at_node (i : Index Z) {y : Model e} (hy : y ∈ (Q i).coordinates.domain)
    (a : P.curve (F.onIndex i) (F.onChart i y) ⟶ C)
    (h : ¬ SmoothAt (P.curve (F.onIndex i) (F.onChart i y)).prestable.projection
      ((F.fixed i hy (𝟙 _)).point o)) :
    ¬ SmoothAt C.prestable.projection ((F.fixed i hy a).point o) := by
  intro hs
  erw [F.fixed_change i hy a, Scheme.Hom.comp_apply] at hs
  have ht := smoothAt_openImmersion C.prestable.projection a.iso.hom hs
  rw [a.hom_over] at ht
  exact h ht

theorem finite_nodes (K : Set Q.Orbits)
    (h : ∀ i y (hy : y ∈ (Q i).coordinates.domain), Q.orbit ⟨i, y, hy⟩ ∈ K →
      ¬ SmoothAt (P.curve (F.onIndex i) (F.onChart i y)).prestable.projection
        ((F.fixed i hy (𝟙 _)).point o))
    (v : P.Orbits) : (K ∩ F.orbitMap R B ⁻¹' {v}).Finite := by
  obtain ⟨⟨j, x, hx⟩, rfl⟩ := P.orbit_surjective v
  have hC : PrestableFieldFibre (P.curve j x).prestable.projection g :=
    (P.family j).family.prestable.geometricFibres ℂ ((P j).coordinates.point x)
  apply finite_nodal_fibre (hr := hr) (C := P.curve j x) hC
  rintro ⟨z, hz, hv⟩
  obtain ⟨⟨i, y, hy⟩, rfl⟩ := Q.orbit_surjective z
  have he : P.orbit (F.projectObject ⟨i, y, hy⟩) = P.orbit ⟨j, x, hx⟩ := hv
  obtain ⟨a⟩ := (P.orbit_eq _ _).mp he
  exact ⟨F.fixed i hy a, ⟨i, y, hy⟩, F.fixed_at_node i hy a (h i y hy hz), rfl, rfl⟩

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
